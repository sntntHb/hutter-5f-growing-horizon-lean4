/-
  Hutter5fGrowingHorizon.lean
  First-principles, standalone pure Lean 4 (Init-only, zero external imports)
  complete resolution of Marcus Hutter's Open Problem 5f (CPCUH):
  "Posterior convergence for unbounded / slowly growing horizon"
  from "Open Problems in Universal Induction & Intelligence" (arXiv:0907.0746v1).
-/

namespace Hutter5f

/-! ## Section 1: Exact Rational Numbers `Q` -/

structure QPre where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QPre

def equiv (a b : QPre) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : QPre) : equiv a a := rfl
theorem equiv_symm {a b : QPre} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : QPre} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance setoid : Setoid QPre where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofInt (z : Int) : QPre := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : QPre := ⟨(n : Int), 1, by omega⟩

def add (a b : QPre) : QPre :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QPre) : QPre := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QPre) : QPre :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : QPre) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def abs (a : QPre) : QPre := ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩

theorem add_resp {a1 a2 b1 b2 : QPre} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (add a1 b1) (add a2 b2) := by
  unfold equiv add at *
  simp only [Int.natCast_mul]
  grind

theorem neg_resp {a1 a2 : QPre} (ha : equiv a1 a2) : equiv (neg a1) (neg a2) := by
  unfold equiv neg at *; grind

theorem mul_resp {a1 a2 b1 b2 : QPre} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mul a1 b1) (mul a2 b2) := by
  unfold equiv mul at *
  simp only [Int.natCast_mul]; grind

theorem le_resp {a1 a2 b1 b2 : QPre} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  suffices ∀ x1 x2 y1 y2 : QPre, equiv x1 x2 → equiv y1 y2 → le x1 y1 → le x2 y2 from
    ⟨this a1 a2 b1 b2 ha hb, this a2 a1 b2 b1 ha.symm hb.symm⟩
  intro x1 x2 y1 y2 hx hy hle
  unfold equiv le at *
  have hd : (0 : Int) < (x1.den : Int) * (y1.den : Int) :=
    Int.mul_pos (by have := x1.den_pos; omega) (by have := y1.den_pos; omega)
  have hd2 : (0 : Int) ≤ (x2.den : Int) * (y2.den : Int) :=
    Int.mul_nonneg (by have := x2.den_pos; omega) (by have := y2.den_pos; omega)
  have h1 : x2.num * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) =
            x1.num * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int)) := by grind
  have h2 : y2.num * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) =
            y1.num * (x1.den : Int) * ((x2.den : Int) * (y2.den : Int)) := by grind
  have hmul : x2.num * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) ≤
              y2.num * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
    rw [h1, h2]; exact Int.mul_le_mul_of_nonneg_right hle hd2
  exact Int.le_of_mul_le_mul_right hmul hd

theorem abs_resp {a1 a2 : QPre} (ha : equiv a1 a2) : equiv (abs a1) (abs a2) := by
  unfold equiv abs at *
  have h1 : (a1.num * (a2.den : Int)).natAbs = (a2.num * (a1.den : Int)).natAbs := by rw [ha]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 : ((a1.num.natAbs * a2.den : Nat) : Int) = ((a2.num.natAbs * a1.den : Nat) : Int) := by
    rw [h1]
  simpa [Int.natCast_mul] using h2

end QPre

def Q : Type := Quotient QPre.setoid

namespace Q

def mk (a : QPre) : Q := Quotient.mk QPre.setoid a
def ofInt (z : Int) : Q := mk (QPre.ofInt z)
def ofNat (n : Nat) : Q := mk (QPre.ofNat n)
def zero : Q := ofNat 0
def one : Q := ofNat 1

instance : Zero Q := ⟨zero⟩
instance : One Q := ⟨one⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (QPre.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QPre.add_resp ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => mk (QPre.neg a))
    (fun _ _ ha => Quotient.sound (QPre.neg_resp ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (QPre.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QPre.mul_resp ha hb))

def abs : Q → Q :=
  Quotient.lift (fun a => mk (QPre.abs a))
    (fun _ _ ha => Quotient.sound (QPre.abs_resp ha))

def le : Q → Q → Prop :=
  Quotient.lift₂ QPre.le (fun _ _ _ _ ha hb => propext (QPre.le_resp ha hb))

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

def invNat (n : Nat) (hn : 0 < n) : Q := mk ⟨1, n, hn⟩
def invPow2 (k : Nat) : Q := invNat (2 ^ k) (Nat.pow_pos (by omega))
def divNat (a : Q) (n : Nat) (hn : 0 < n) : Q := a * invNat n hn

def invPos (a : Q) (_ha : 0 < a) : Q :=
  Quotient.liftOn a
    (fun p =>
      if h : 0 < p.num then
        mk ⟨(p.den : Int), p.num.natAbs, by omega⟩
      else 0)
    (by
      intro p1 p2 heq
      have heq' : QPre.equiv p1 p2 := heq
      have hiff : 0 < p1.num ↔ 0 < p2.num := by
        unfold QPre.equiv at heq'
        have hd1 := p1.den_pos; have hd2 := p2.den_pos
        constructor <;> intro h
        · have : 0 < p2.num * (p1.den : Int) := by rw [← heq']; exact Int.mul_pos h (by omega)
          exact Int.pos_of_mul_pos_left this (by omega)
        · have : 0 < p1.num * (p2.den : Int) := by rw [heq']; exact Int.mul_pos h (by omega)
          exact Int.pos_of_mul_pos_left this (by omega)
      split
      · rename_i h1
        rw [dite_eq_left (hiff.mp h1)]
        apply Quotient.sound
        show QPre.equiv _ _
        unfold QPre.equiv at *
        have hn1 : ((p1.num.natAbs : Nat) : Int) = p1.num := Int.natAbs_of_nonneg (by omega)
        have hn2 : ((p2.num.natAbs : Nat) : Int) = p2.num := Int.natAbs_of_nonneg (by omega)
        grind
      · rename_i h1
        rw [dite_eq_right (fun h2 => h1 (hiff.mpr h2))])

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.add; simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.add; simp only [Int.natCast_mul]; grind

theorem add_zero (a : Q) : a + 0 = a := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.ofNat; simp

theorem zero_add (a : Q) : 0 + a = a := by rw [add_comm, add_zero]

theorem add_neg (a : Q) : a + (-a) = 0 := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.neg QPre.ofNat; grind

theorem mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.mul; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.mul; simp only [Int.natCast_mul]; grind

theorem mul_one (a : Q) : a * 1 = a := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat; simp

theorem one_mul (a : Q) : 1 * a = a := by rw [mul_comm, mul_one]

theorem mul_zero (a : Q) : a * 0 = 0 := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat; simp

theorem zero_mul (a : Q) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.add; simp only [Int.natCast_mul]; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_self (a : Q) : a - a = 0 := add_neg a

theorem neg_neg (a : Q) : -(-a) = a := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.neg; simp

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.neg QPre.add; simp only [Int.natCast_mul]; grind

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.neg QPre.mul; grind

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem le_refl (a : Q) : a ≤ a := by
  refine Quotient.inductionOn a (fun p => Int.le_refl _)

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  revert h1 h2
  refine Quotient.inductionOn₃ a b c (fun p q r h1 h2 => ?_)
  change QPre.le p q at h1; change QPre.le q r at h2; show QPre.le p r
  unfold QPre.le at *
  have hq : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  have hr : (0 : Int) ≤ (r.den : Int) := by have := r.den_pos; omega
  have hp : (0 : Int) ≤ (p.den : Int) := by have := p.den_pos; omega
  have m1 : p.num * (r.den : Int) * (q.den : Int) ≤ q.num * (p.den : Int) * (r.den : Int) := by
    rw [Int.mul_right_comm p.num]; exact Int.mul_le_mul_of_nonneg_right h1 hr
  have m2 : q.num * (p.den : Int) * (r.den : Int) ≤ r.num * (p.den : Int) * (q.den : Int) := by
    rw [Int.mul_right_comm q.num, Int.mul_right_comm r.num]
    exact Int.mul_le_mul_of_nonneg_right h2 hp
  exact Int.le_of_mul_le_mul_right (Int.le_trans m1 m2) hq

instance : Trans (α := Q) LE.le LE.le LE.le := ⟨fun h1 h2 => le_trans h1 h2⟩

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  revert h1 h2
  refine Quotient.inductionOn₂ a b (fun p q h1 h2 => Quotient.sound ?_)
  show QPre.equiv p q; exact Int.le_antisymm h1 h2

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b (fun p q => Int.le_total _ _)

theorem lt_iff_not_le {a b : Q} : a < b ↔ ¬ b ≤ a := by
  constructor
  · intro ⟨hle, hne⟩ hba; exact hne (le_antisymm hle hba)
  · intro hnot
    cases le_total a b with
    | inl h => exact ⟨h, fun heq => hnot (heq ▸ le_refl a)⟩
    | inr h => exact absurd h hnot

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  revert h
  refine Quotient.inductionOn₃ a b c (fun p q r h => ?_)
  change QPre.le p q at h; show QPre.le (p.add r) (q.add r)
  unfold QPre.le QPre.add at *; simp only [Int.natCast_mul]
  have hr2 : (0 : Int) ≤ (r.den : Int) * (r.den : Int) :=
    Int.mul_nonneg (by have := r.den_pos; omega) (by have := r.den_pos; omega)
  have hmul := Int.mul_le_mul_of_nonneg_right h hr2
  have h1 : (p.num * (r.den : Int) + r.num * (p.den : Int)) * ((q.den : Int) * (r.den : Int)) =
            p.num * (q.den : Int) * ((r.den : Int) * (r.den : Int)) +
            r.num * (p.den : Int) * (q.den : Int) * (r.den : Int) := by grind
  have h2 : (q.num * (r.den : Int) + r.num * (q.den : Int)) * ((p.den : Int) * (r.den : Int)) =
            q.num * (p.den : Int) * ((r.den : Int) * (r.den : Int)) +
            r.num * (p.den : Int) * (q.den : Int) * (r.den : Int) := by grind
  rw [h1, h2]; exact Int.add_le_add_right hmul _

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  calc a + c ≤ b + c := add_le_add_right h1 c
    _ = c + b := add_comm b c
    _ ≤ d + b := add_le_add_right h2 b
    _ = b + d := add_comm d b

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  revert h hc
  refine Quotient.inductionOn₃ a b c (fun p q r h hc => ?_)
  change QPre.le p q at h; change QPre.le (QPre.ofNat 0) r at hc
  show QPre.le (r.mul p) (r.mul q)
  unfold QPre.le QPre.mul QPre.ofNat at *; simp only [Int.natCast_mul] at *
  have hrc : 0 ≤ r.num := by omega
  have hr : (0 : Int) ≤ r.num * (r.den : Int) := Int.mul_nonneg hrc (by have := r.den_pos; omega)
  have hmul := Int.mul_le_mul_of_nonneg_right h hr
  have h1 : r.num * p.num * ((r.den : Int) * (q.den : Int)) =
            p.num * (q.den : Int) * (r.num * (r.den : Int)) := by grind
  have h2 : r.num * q.num * ((r.den : Int) * (p.den : Int)) =
            q.num * (p.den : Int) * (r.num * (r.den : Int)) := by grind
  rw [h1, h2]; exact hmul

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha; rwa [mul_zero] at h

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  show QPre.le (QPre.ofNat m) (QPre.ofNat n); unfold QPre.le QPre.ofNat; dsimp; omega

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n := ofNat_le_ofNat (Nat.zero_le n)

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  refine Quotient.inductionOn a (fun p => ?_)
  show QPre.le (QPre.ofNat 0) (QPre.abs p); unfold QPre.le QPre.abs QPre.ofNat; dsimp; omega

theorem abs_eq_self {a : Q} (h : 0 ≤ a) : abs a = a := by
  revert h
  refine Quotient.inductionOn a (fun p h => Quotient.sound ?_)
  change QPre.le (QPre.ofNat 0) p at h; show QPre.equiv (QPre.abs p) p
  unfold QPre.le QPre.ofNat at h; unfold QPre.equiv QPre.abs; dsimp at *
  have hp : 0 ≤ p.num := by omega
  rw [Int.natAbs_of_nonneg hp]

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.abs QPre.neg; rw [Int.natAbs_neg]

theorem le_abs (a : Q) : a ≤ abs a := by
  refine Quotient.inductionOn a (fun p => ?_)
  show QPre.le p (QPre.abs p); unfold QPre.le QPre.abs; dsimp
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by have := p.den_pos; omega)

theorem neg_abs_le (a : Q) : -abs a ≤ a := by
  refine Quotient.inductionOn a (fun p => ?_)
  show QPre.le (QPre.neg (QPre.abs p)) p; unfold QPre.le QPre.neg QPre.abs; dsimp
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by have := p.den_pos; omega)

theorem abs_le_iff {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  show QPre.le (QPre.abs p) q ↔ QPre.le (QPre.neg q) p ∧ QPre.le p q
  unfold QPre.le QPre.abs QPre.neg; dsimp
  have hdp : (0 : Int) < (p.den : Int) := by have := p.den_pos; omega
  have hdq : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  constructor
  · intro h
    constructor
    · have h1 := Int.mul_le_mul_of_nonneg_right (show -p.num ≤ (p.num.natAbs : Int) by omega) (Int.le_of_lt hdq)
      have h2 := Int.le_trans h1 h
      rw [Int.neg_mul] at h2 ⊢; omega
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hdq)) h
  · intro ⟨h1, h2⟩
    rw [Int.neg_mul] at h1
    by_cases hp : 0 ≤ p.num
    · have : (p.num.natAbs : Int) = p.num := Int.natAbs_of_nonneg hp
      rw [this]; exact h2
    · have hn : (p.num.natAbs : Int) = -p.num := by omega
      rw [hn, Int.neg_mul]; omega

theorem abs_add (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]; exact add_le_add (neg_abs_le a) (neg_abs_le b)
  · exact add_le_add (le_abs a) (le_abs b)

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [← abs_neg (a - b), h]

theorem abs_sub_triangle (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
        ← add_assoc (-b) b (-c), add_comm (-b) b, add_neg, zero_add]
  rw [h]; exact abs_add (a - b) (b - c)

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  show QPre.equiv _ _; unfold QPre.equiv QPre.abs QPre.mul; dsimp
  rw [Int.natAbs_mul]; change ((p.num.natAbs * q.num.natAbs : Nat) : Int) * _ = _
  rw [Int.natCast_mul]

theorem invPow2_pos (k : Nat) : 0 < invPow2 k := by
  constructor
  · show QPre.le (QPre.ofNat 0) ⟨1, 2 ^ k, _⟩; unfold QPre.le QPre.ofNat; dsimp; omega
  · intro h
    have heq : QPre.equiv (QPre.ofNat 0) ⟨1, 2 ^ k, _⟩ := Quotient.exact h
    unfold QPre.equiv QPre.ofNat at heq; dsimp at heq; omega

theorem invPow2_succ_add (k : Nat) : invPow2 (k + 1) + invPow2 (k + 1) = invPow2 k := by
  apply Quotient.sound
  show QPre.equiv _ _
  unfold QPre.equiv QPre.add
  change (1 * (2 ^ (k + 1) : Int) + 1 * (2 ^ (k + 1) : Int)) * (2 ^ k : Int) =
         1 * ((2 ^ (k + 1) * 2 ^ (k + 1) : Nat) : Int)
  simp only [Int.natCast_mul, Nat.pow_succ]
  grind

theorem invPow2_mono {j k : Nat} (h : j ≤ k) : invPow2 k ≤ invPow2 j := by
  show QPre.le ⟨1, 2 ^ k, _⟩ ⟨1, 2 ^ j, _⟩
  unfold QPre.le; simp only [Int.one_mul]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) h)

theorem mul_invPos (a : Q) (ha : 0 < a) : a * invPos a ha = 1 := by
  revert ha
  refine Quotient.inductionOn a (fun p ha => ?_)
  have hp : 0 < p.num := by
    have ⟨hle, hne⟩ := ha
    have h0 : 0 ≤ p.num := by
      change QPre.le (QPre.ofNat 0) p at hle; unfold QPre.le QPre.ofNat at hle; dsimp at hle; omega
    have hnz : p.num ≠ 0 := by
      intro hz; apply hne; apply Quotient.sound
      show QPre.equiv (QPre.ofNat 0) p; unfold QPre.equiv QPre.ofNat; simp [hz]
    omega
  change mk p * (if h : 0 < p.num then mk ⟨(p.den : Int), p.num.natAbs, by omega⟩ else 0) = 1
  rw [dite_eq_left hp]
  apply Quotient.sound
  show QPre.equiv _ _
  unfold QPre.equiv QPre.mul QPre.ofNat
  simp only [Int.natCast_mul]
  have hn : ((p.num.natAbs : Nat) : Int) = p.num := Int.natAbs_of_nonneg (by omega)
  grind

theorem exists_nat_gt (a : Q) : ∃ N : Nat, a ≤ ofNat N := by
  refine Quotient.inductionOn a (fun p => ?_)
  refine ⟨p.num.natAbs, ?_⟩
  show QPre.le p (QPre.ofNat p.num.natAbs)
  unfold QPre.le QPre.ofNat; dsimp
  have h1 : p.num ≤ (p.num.natAbs : Int) := by omega
  have h2 : (p.num.natAbs : Int) ≤ (p.num.natAbs : Int) * (p.den : Int) := by
    have hd := p.den_pos
    calc (p.num.natAbs : Int) = (p.num.natAbs : Int) * 1 := (Int.mul_one _).symm
      _ ≤ (p.num.natAbs : Int) * (p.den : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem exists_pow2_gt (a : Q) : ∃ k : Nat, a ≤ ofNat (2 ^ k) := by
  obtain ⟨N, hN⟩ := exists_nat_gt a
  exact ⟨N, le_trans hN (ofNat_le_ofNat (Nat.le_of_lt Nat.lt_two_pow_self))⟩

end Q

/-! ## Section 2: Cauchy Reals `R` -/

def IsCauchy (f : Nat → Q) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (f m - f n) ≤ Q.invPow2 k

structure RPre where
  seq : Nat → Q
  cauchy : IsCauchy seq

namespace RPre

def equiv (a b : RPre) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) ≤ Q.invPow2 k

theorem equiv_refl (a : RPre) : equiv a a := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
  exact (Q.invPow2_pos k).1

theorem equiv_symm {a b : RPre} (h : equiv a b) : equiv b a := by
  intro k; obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : RPre} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  intro k
  obtain ⟨N1, hN1⟩ := h1 (k + 1)
  obtain ⟨N2, hN2⟩ := h2 (k + 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  calc Q.abs (a.seq n - c.seq n)
      ≤ Q.abs (a.seq n - b.seq n) + Q.abs (b.seq n - c.seq n) := Q.abs_sub_triangle _ _ _
    _ ≤ Q.invPow2 (k + 1) + Q.invPow2 (k + 1) :=
        Q.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                     (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    _ = Q.invPow2 k := Q.invPow2_succ_add k

instance setoid : Setoid RPre where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

theorem bounded (a : RPre) : ∃ B : Nat, ∀ n : Nat, Q.abs (a.seq n) ≤ Q.ofNat (2 ^ B) := by
  obtain ⟨N, hN⟩ := a.cauchy 0
  have hfin : ∀ M : Nat, ∃ C : Nat, ∀ n : Nat, n ≤ M → Q.abs (a.seq n) ≤ Q.ofNat (2 ^ C) := by
    intro M
    induction M with
    | zero =>
      obtain ⟨C, hC⟩ := Q.exists_pow2_gt (Q.abs (a.seq 0))
      exact ⟨C, fun n hn => by cases hn; exact hC⟩
    | succ m ih =>
      obtain ⟨C1, hC1⟩ := ih
      obtain ⟨C2, hC2⟩ := Q.exists_pow2_gt (Q.abs (a.seq (m + 1)))
      refine ⟨Nat.max C1 C2, fun n hn => ?_⟩
      by_cases hle : n ≤ m
      · exact Q.le_trans (hC1 n hle)
          (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (Nat.le_max_left C1 C2)))
      · have heq : n = m + 1 := by omega
        rw [heq]
        exact Q.le_trans hC2
          (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (Nat.le_max_right C1 C2)))
  obtain ⟨C, hC⟩ := hfin N
  refine ⟨C + 1, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hC n hn)
      (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (by omega)))
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := by
      have hsub : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq N), Q.add_neg, Q.add_zero]
      conv => lhs; rw [hsub]
      exact Q.abs_add _ _
    have h1 : Q.invPow2 0 ≤ Q.ofNat (2 ^ C) := by
      have h1eq : Q.invPow2 0 = Q.ofNat 1 := Quotient.sound (by
        show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
      rw [h1eq]
      exact Q.ofNat_le_ofNat (Nat.pow_pos (by omega))
    have hsum : Q.ofNat (2 ^ C) + Q.ofNat (2 ^ C) = Q.ofNat (2 ^ (C + 1)) := by
      apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.ofNat
      simp only [Int.natCast_mul, Nat.pow_succ]; grind
    calc Q.abs (a.seq n)
        ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := htri
      _ ≤ Q.invPow2 0 + Q.ofNat (2 ^ C) := Q.add_le_add hdiff (hC N (Nat.le_refl N))
      _ ≤ Q.ofNat (2 ^ C) + Q.ofNat (2 ^ C) := Q.add_le_add h1 (Q.le_refl _)
      _ = Q.ofNat (2 ^ (C + 1)) := hsum

def ofQ (q : Q) : RPre := ⟨fun _ => q, fun k => ⟨0, fun _ _ _ _ => by
  rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact (Q.invPow2_pos k).1⟩⟩

def add (a b : RPre) : RPre :=
  ⟨fun n => a.seq n + b.seq n, by
    intro k
    obtain ⟨Na, hNa⟩ := a.cauchy (k + 1)
    obtain ⟨Nb, hNb⟩ := b.cauchy (k + 1)
    refine ⟨Nat.max Na Nb, fun m n hm hn => ?_⟩
    have hrew : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
                (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [hrew]
    calc Q.abs ((a.seq m - a.seq n) + (b.seq m - b.seq n))
        ≤ Q.abs (a.seq m - a.seq n) + Q.abs (b.seq m - b.seq n) := Q.abs_add _ _
      _ ≤ Q.invPow2 (k + 1) + Q.invPow2 (k + 1) :=
          Q.add_le_add (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
                       (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
      _ = Q.invPow2 k := Q.invPow2_succ_add k⟩

def neg (a : RPre) : RPre :=
  ⟨fun n => -a.seq n, by
    intro k; obtain ⟨N, hN⟩ := a.cauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    have hrew : (-a.seq m) - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [hrew, Q.abs_neg]
    exact hN m n hm hn⟩

private theorem pow2_mul_invPow2 (B k : Nat) :
    Q.ofNat (2 ^ B) * Q.invPow2 (k + B) = Q.invPow2 k := by
  apply Quotient.sound
  show QPre.equiv _ _
  unfold QPre.equiv QPre.mul QPre.ofNat
  change ((2 ^ B : Nat) : Int) * 1 * ((2 ^ k : Nat) : Int) = 1 * ((1 * 2 ^ (k + B) : Nat) : Int)
  simp only [Int.mul_one, Int.one_mul, Nat.one_mul]
  rw [← Int.natCast_mul, ← Nat.pow_add, Nat.add_comm]

def mul (a b : RPre) : RPre :=
  ⟨fun n => a.seq n * b.seq n, by
    intro k
    obtain ⟨Ba, hBa⟩ := bounded a
    obtain ⟨Bb, hBb⟩ := bounded b
    obtain ⟨Na, hNa⟩ := a.cauchy (k + 1 + Bb)
    obtain ⟨Nb, hNb⟩ := b.cauchy (k + 1 + Ba)
    refine ⟨Nat.max Na Nb, fun m n hm hn => ?_⟩
    have hrew : a.seq m * b.seq m - a.seq n * b.seq n =
                (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg, Q.add_assoc,
          ← Q.add_assoc (-(a.seq n * b.seq m)), Q.add_comm (-(a.seq n * b.seq m)),
          Q.add_neg, Q.zero_add]
    rw [hrew]
    have h1 : Q.abs ((a.seq m - a.seq n) * b.seq m) ≤ Q.invPow2 (k + 1) := by
      rw [Q.abs_mul]
      calc Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m)
          ≤ Q.abs (a.seq m - a.seq n) * Q.ofNat (2 ^ Bb) :=
            Q.mul_le_mul_of_nonneg_left (hBb m) (Q.abs_nonneg _)
        _ = Q.ofNat (2 ^ Bb) * Q.abs (a.seq m - a.seq n) := Q.mul_comm _ _
        _ ≤ Q.ofNat (2 ^ Bb) * Q.invPow2 (k + 1 + Bb) :=
            Q.mul_le_mul_of_nonneg_left
              (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
              (Q.ofNat_nonneg _)
        _ = Q.invPow2 (k + 1) := pow2_mul_invPow2 Bb (k + 1)
    have h2 : Q.abs (a.seq n * (b.seq m - b.seq n)) ≤ Q.invPow2 (k + 1) := by
      rw [Q.abs_mul]
      calc Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n)
          ≤ Q.ofNat (2 ^ Ba) * Q.abs (b.seq m - b.seq n) := by
            rw [Q.mul_comm, Q.mul_comm (Q.ofNat (2 ^ Ba))]
            exact Q.mul_le_mul_of_nonneg_left (hBa n) (Q.abs_nonneg _)
        _ ≤ Q.ofNat (2 ^ Ba) * Q.invPow2 (k + 1 + Ba) :=
            Q.mul_le_mul_of_nonneg_left
              (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
              (Q.ofNat_nonneg _)
        _ = Q.invPow2 (k + 1) := pow2_mul_invPow2 Ba (k + 1)
    calc Q.abs ((a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n))
        ≤ Q.abs ((a.seq m - a.seq n) * b.seq m) + Q.abs (a.seq n * (b.seq m - b.seq n)) := Q.abs_add _ _
      _ ≤ Q.invPow2 (k + 1) + Q.invPow2 (k + 1) := Q.add_le_add h1 h2
      _ = Q.invPow2 k := Q.invPow2_succ_add k⟩

def le (a b : RPre) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + Q.invPow2 k

def abs (a : RPre) : RPre :=
  ⟨fun n => Q.abs (a.seq n), by
    intro k; obtain ⟨N, hN⟩ := a.cauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    rw [Q.abs_le_iff]
    have hdiff := hN m n hm hn
    have h1 : Q.abs (a.seq m) ≤ Q.abs (a.seq n) + Q.abs (a.seq m - a.seq n) := by
      have hs : a.seq m = a.seq n + (a.seq m - a.seq n) := by
        rw [Q.sub_eq_add_neg, Q.add_comm (a.seq m), ← Q.add_assoc, Q.add_neg, Q.zero_add]
      conv => lhs; rw [hs]
      exact Q.abs_add _ _
    have h2 : Q.abs (a.seq n) ≤ Q.abs (a.seq m) + Q.abs (a.seq m - a.seq n) := by
      have hs : a.seq n = a.seq m + (a.seq n - a.seq m) := by
        rw [Q.sub_eq_add_neg, Q.add_comm (a.seq n), ← Q.add_assoc, Q.add_neg, Q.zero_add]
      rw [Q.abs_sub_comm (a.seq m) (a.seq n)]
      conv => lhs; rw [hs]
      exact Q.abs_add _ _
    constructor
    · have h3 := Q.add_le_add_right (Q.le_trans h2 (Q.add_le_add (Q.le_refl _) hdiff))
        (-Q.abs (a.seq n) + -Q.invPow2 k)
      have hl : Q.abs (a.seq n) + (-Q.abs (a.seq n) + -Q.invPow2 k) = -Q.invPow2 k := by
        rw [← Q.add_assoc, Q.add_neg, Q.zero_add]
      have hr : Q.abs (a.seq m) + Q.invPow2 k + (-Q.abs (a.seq n) + -Q.invPow2 k) =
                Q.abs (a.seq m) - Q.abs (a.seq n) := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (Q.invPow2 k),
            Q.add_comm (Q.invPow2 k) (-Q.abs (a.seq n)), Q.add_assoc (-Q.abs (a.seq n)),
            Q.add_neg, Q.add_zero]
      rw [hl, hr] at h3; exact h3
    · have h3 := Q.add_le_add_right (Q.le_trans h1 (Q.add_le_add (Q.le_refl _) hdiff))
        (-Q.abs (a.seq n))
      have hr : Q.abs (a.seq n) + Q.invPow2 k + -Q.abs (a.seq n) = Q.invPow2 k := by
        rw [Q.add_comm (Q.abs (a.seq n)), Q.add_assoc, Q.add_neg, Q.add_zero]
      rw [hr] at h3; exact h3⟩

theorem add_resp {a1 a2 b1 b2 : RPre} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (add a1 b1) (add a2 b2) := by
  intro k
  obtain ⟨Na, hNa⟩ := ha (k + 1)
  obtain ⟨Nb, hNb⟩ := hb (k + 1)
  refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
  have hrew : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
              (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, ← Q.add_assoc (b1.seq n), Q.add_comm (b1.seq n) (-a2.seq n),
        Q.add_assoc (-a2.seq n), ← Q.add_assoc]
  show Q.abs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) ≤ Q.invPow2 k
  rw [hrew]
  calc Q.abs ((a1.seq n - a2.seq n) + (b1.seq n - b2.seq n))
      ≤ Q.abs (a1.seq n - a2.seq n) + Q.abs (b1.seq n - b2.seq n) := Q.abs_add _ _
    _ ≤ Q.invPow2 (k + 1) + Q.invPow2 (k + 1) :=
        Q.add_le_add (hNa n (Nat.le_trans (Nat.le_max_left _ _) hn))
                     (hNb n (Nat.le_trans (Nat.le_max_right _ _) hn))
    _ = Q.invPow2 k := Q.invPow2_succ_add k

theorem neg_resp {a1 a2 : RPre} (ha : equiv a1 a2) : equiv (neg a1) (neg a2) := by
  intro k; obtain ⟨N, hN⟩ := ha k
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (-a1.seq n - -a2.seq n) ≤ Q.invPow2 k
  have hrew : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [hrew, Q.abs_neg]; exact hN n hn

theorem mul_resp {a1 a2 b1 b2 : RPre} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mul a1 b1) (mul a2 b2) := by
  intro k
  obtain ⟨Ba, hBa⟩ := bounded a2
  obtain ⟨Bb, hBb⟩ := bounded b1
  obtain ⟨Na, hNa⟩ := ha (k + 1 + Bb)
  obtain ⟨Nb, hNb⟩ := hb (k + 1 + Ba)
  refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
  show Q.abs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) ≤ Q.invPow2 k
  have hrew : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
              (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg, Q.add_assoc,
        ← Q.add_assoc (-(a2.seq n * b1.seq n)), Q.add_comm (-(a2.seq n * b1.seq n)),
        Q.add_neg, Q.zero_add]
  rw [hrew]
  have h1 : Q.abs ((a1.seq n - a2.seq n) * b1.seq n) ≤ Q.invPow2 (k + 1) := by
    rw [Q.abs_mul]
    calc Q.abs (a1.seq n - a2.seq n) * Q.abs (b1.seq n)
        ≤ Q.abs (a1.seq n - a2.seq n) * Q.ofNat (2 ^ Bb) :=
          Q.mul_le_mul_of_nonneg_left (hBb n) (Q.abs_nonneg _)
      _ = Q.ofNat (2 ^ Bb) * Q.abs (a1.seq n - a2.seq n) := Q.mul_comm _ _
      _ ≤ Q.ofNat (2 ^ Bb) * Q.invPow2 (k + 1 + Bb) :=
          Q.mul_le_mul_of_nonneg_left (hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)) (Q.ofNat_nonneg _)
      _ = Q.invPow2 (k + 1) := pow2_mul_invPow2 Bb (k + 1)
  have h2 : Q.abs (a2.seq n * (b1.seq n - b2.seq n)) ≤ Q.invPow2 (k + 1) := by
    rw [Q.abs_mul]
    calc Q.abs (a2.seq n) * Q.abs (b1.seq n - b2.seq n)
        ≤ Q.ofNat (2 ^ Ba) * Q.abs (b1.seq n - b2.seq n) := by
          rw [Q.mul_comm, Q.mul_comm (Q.ofNat (2 ^ Ba))]
          exact Q.mul_le_mul_of_nonneg_left (hBa n) (Q.abs_nonneg _)
      _ ≤ Q.ofNat (2 ^ Ba) * Q.invPow2 (k + 1 + Ba) :=
          Q.mul_le_mul_of_nonneg_left (hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)) (Q.ofNat_nonneg _)
      _ = Q.invPow2 (k + 1) := pow2_mul_invPow2 Ba (k + 1)
  calc Q.abs ((a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n))
      ≤ Q.abs ((a1.seq n - a2.seq n) * b1.seq n) + Q.abs (a2.seq n * (b1.seq n - b2.seq n)) := Q.abs_add _ _
    _ ≤ Q.invPow2 (k + 1) + Q.invPow2 (k + 1) := Q.add_le_add h1 h2
    _ = Q.invPow2 k := Q.invPow2_succ_add k

theorem abs_resp {a1 a2 : RPre} (ha : equiv a1 a2) : equiv (abs a1) (abs a2) := by
  intro k; obtain ⟨N, hN⟩ := ha k
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (Q.abs (a1.seq n) - Q.abs (a2.seq n)) ≤ Q.invPow2 k
  rw [Q.abs_le_iff]
  have hdiff := hN n hn
  have h1 : Q.abs (a1.seq n) ≤ Q.abs (a2.seq n) + Q.abs (a1.seq n - a2.seq n) := by
    have hs : a1.seq n = a2.seq n + (a1.seq n - a2.seq n) := by
      rw [Q.sub_eq_add_neg, Q.add_comm (a1.seq n), ← Q.add_assoc, Q.add_neg, Q.zero_add]
    conv => lhs; rw [hs]
    exact Q.abs_add _ _
  have h2 : Q.abs (a2.seq n) ≤ Q.abs (a1.seq n) + Q.abs (a1.seq n - a2.seq n) := by
    have hs : a2.seq n = a1.seq n + (a2.seq n - a1.seq n) := by
      rw [Q.sub_eq_add_neg, Q.add_comm (a2.seq n), ← Q.add_assoc, Q.add_neg, Q.zero_add]
    rw [Q.abs_sub_comm (a1.seq n) (a2.seq n)]
    conv => lhs; rw [hs]
    exact Q.abs_add _ _
  constructor
  · have h3 := Q.add_le_add_right (Q.le_trans h2 (Q.add_le_add (Q.le_refl _) hdiff))
      (-Q.abs (a2.seq n) + -Q.invPow2 k)
    have hl : Q.abs (a2.seq n) + (-Q.abs (a2.seq n) + -Q.invPow2 k) = -Q.invPow2 k := by
      rw [← Q.add_assoc, Q.add_neg, Q.zero_add]
    have hr : Q.abs (a1.seq n) + Q.invPow2 k + (-Q.abs (a2.seq n) + -Q.invPow2 k) =
              Q.abs (a1.seq n) - Q.abs (a2.seq n) := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (Q.invPow2 k),
          Q.add_comm (Q.invPow2 k) (-Q.abs (a2.seq n)), Q.add_assoc (-Q.abs (a2.seq n)),
          Q.add_neg, Q.add_zero]
    rw [hl, hr] at h3; exact h3
  · have h3 := Q.add_le_add_right (Q.le_trans h1 (Q.add_le_add (Q.le_refl _) hdiff))
      (-Q.abs (a2.seq n))
    have hr : Q.abs (a2.seq n) + Q.invPow2 k + -Q.abs (a2.seq n) = Q.invPow2 k := by
      rw [Q.add_comm (Q.abs (a2.seq n)), Q.add_assoc, Q.add_neg, Q.add_zero]
    rw [hr] at h3; exact h3

theorem le_resp {a1 a2 b1 b2 : RPre} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  suffices ∀ x1 x2 y1 y2 : RPre, equiv x1 x2 → equiv y1 y2 → le x1 y1 → le x2 y2 from
    ⟨this a1 a2 b1 b2 ha hb, this a2 a1 b2 b1 (equiv_symm ha) (equiv_symm hb)⟩
  intro x1 x2 y1 y2 hx hy hle k
  obtain ⟨N1, hN1⟩ := hx (k + 2)
  obtain ⟨N2, hN2⟩ := hy (k + 2)
  obtain ⟨N3, hN3⟩ := hle (k + 1)
  refine ⟨Nat.max (Nat.max N1 N2) N3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
  have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 : x2.seq n ≤ x1.seq n + Q.invPow2 (k + 2) := by
    have hdiff := (Q.abs_le_iff.mp (hN1 n hn1)).1
    have hadd := Q.add_le_add_right hdiff (x2.seq n + Q.invPow2 (k + 2))
    have hl : -Q.invPow2 (k + 2) + (x2.seq n + Q.invPow2 (k + 2)) = x2.seq n := by
      rw [Q.add_comm (x2.seq n), ← Q.add_assoc, Q.add_comm (-Q.invPow2 (k + 2)), Q.add_neg, Q.zero_add]
    have hr : (x1.seq n - x2.seq n) + (x2.seq n + Q.invPow2 (k + 2)) = x1.seq n + Q.invPow2 (k + 2) := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-x2.seq n), Q.add_comm (-x2.seq n), Q.add_neg, Q.zero_add]
    rw [hl, hr] at hadd; exact hadd
  have h2 : y1.seq n ≤ y2.seq n + Q.invPow2 (k + 2) := by
    have hdiff := (Q.abs_le_iff.mp (hN2 n hn2)).2
    have hadd := Q.add_le_add_right hdiff (y2.seq n)
    have hl : (y1.seq n - y2.seq n) + y2.seq n = y1.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y2.seq n), Q.add_neg, Q.add_zero]
    rw [hl, Q.add_comm (Q.invPow2 (k + 2))] at hadd; exact hadd
  have h3 := hN3 n hn3
  calc x2.seq n
      ≤ x1.seq n + Q.invPow2 (k + 2) := h1
    _ ≤ (y1.seq n + Q.invPow2 (k + 1)) + Q.invPow2 (k + 2) := Q.add_le_add_right h3 _
    _ ≤ ((y2.seq n + Q.invPow2 (k + 2)) + Q.invPow2 (k + 1)) + Q.invPow2 (k + 2) :=
        Q.add_le_add_right (Q.add_le_add_right h2 _) _
    _ = y2.seq n + ((Q.invPow2 (k + 2) + Q.invPow2 (k + 2)) + Q.invPow2 (k + 1)) := by
        rw [Q.add_assoc, Q.add_assoc, Q.add_comm (Q.invPow2 (k + 1)) (Q.invPow2 (k + 2)),
            ← Q.add_assoc (Q.invPow2 (k + 2))]
    _ = y2.seq n + Q.invPow2 k := by
        rw [Q.invPow2_succ_add (k + 1), Q.invPow2_succ_add k]

end RPre

def R : Type := Quotient RPre.setoid

namespace R

def mk (a : RPre) : R := Quotient.mk RPre.setoid a
def ofQ (q : Q) : R := mk (RPre.ofQ q)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
def ofInt (z : Int) : R := ofQ (Q.ofInt z)

instance : Zero R := ⟨ofNat 0⟩
instance : One R := ⟨ofNat 1⟩
instance (n : Nat) : OfNat R n := ⟨ofNat n⟩

def add : R → R → R :=
  Quotient.lift₂ (fun a b => mk (RPre.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RPre.add_resp ha hb))

def neg : R → R :=
  Quotient.lift (fun a => mk (RPre.neg a))
    (fun _ _ ha => Quotient.sound (RPre.neg_resp ha))

def sub (a b : R) : R := add a (neg b)

def mul : R → R → R :=
  Quotient.lift₂ (fun a b => mk (RPre.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RPre.mul_resp ha hb))

def abs : R → R :=
  Quotient.lift (fun a => mk (RPre.abs a))
    (fun _ _ ha => Quotient.sound (RPre.abs_resp ha))

def le : R → R → Prop :=
  Quotient.lift₂ RPre.le (fun _ _ _ _ ha hb => propext (RPre.le_resp ha hb))

def lt (a b : R) : Prop := le a b ∧ a ≠ b

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩
instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

private theorem eq_of_pointwise {a b : RPre} (h : ∀ n, a.seq n = b.seq n) : mk a = mk b := by
  apply Quotient.sound
  show RPre.equiv a b
  intro k; refine ⟨0, fun n _ => ?_⟩
  rw [h n, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
  exact (Q.invPow2_pos k).1

theorem add_comm (a b : R) : a + b = b + a :=
  Quotient.inductionOn₂ a b (fun p q => eq_of_pointwise (fun n => Q.add_comm (p.seq n) (q.seq n)))

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c (fun p q r => eq_of_pointwise (fun n => Q.add_assoc (p.seq n) (q.seq n) (r.seq n)))

theorem add_zero (a : R) : a + 0 = a :=
  Quotient.inductionOn a (fun p => eq_of_pointwise (fun n => Q.add_zero (p.seq n)))

theorem zero_add (a : R) : 0 + a = a := by rw [add_comm, add_zero]

theorem add_neg (a : R) : a + (-a) = 0 :=
  Quotient.inductionOn a (fun p => eq_of_pointwise (fun n => Q.add_neg (p.seq n)))

theorem sub_self (a : R) : a - a = 0 := add_neg a

theorem neg_neg (a : R) : -(-a) = a :=
  Quotient.inductionOn a (fun p => eq_of_pointwise (fun n => Q.neg_neg (p.seq n)))

theorem neg_add (a b : R) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b (fun p q => eq_of_pointwise (fun n => Q.neg_add (p.seq n) (q.seq n)))

theorem mul_comm (a b : R) : a * b = b * a :=
  Quotient.inductionOn₂ a b (fun p q => eq_of_pointwise (fun n => Q.mul_comm (p.seq n) (q.seq n)))

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c (fun p q r => eq_of_pointwise (fun n => Q.mul_assoc (p.seq n) (q.seq n) (r.seq n)))

theorem mul_one (a : R) : a * 1 = a :=
  Quotient.inductionOn a (fun p => eq_of_pointwise (fun n => Q.mul_one (p.seq n)))

theorem one_mul (a : R) : 1 * a = a := by rw [mul_comm, mul_one]

theorem mul_zero (a : R) : a * 0 = 0 :=
  Quotient.inductionOn a (fun p => eq_of_pointwise (fun n => Q.mul_zero (p.seq n)))

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c (fun p q r => eq_of_pointwise (fun n => Q.left_distrib (p.seq n) (q.seq n) (r.seq n)))

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c :=
  Quotient.inductionOn₃ a b c (fun p q r => eq_of_pointwise (fun n => Q.right_distrib (p.seq n) (q.seq n) (r.seq n)))

theorem neg_mul (a b : R) : (-a) * b = -(a * b) :=
  Quotient.inductionOn₂ a b (fun p q => eq_of_pointwise (fun n => Q.neg_mul (p.seq n) (q.seq n)))

theorem mul_neg (a b : R) : a * (-b) = -(a * b) :=
  Quotient.inductionOn₂ a b (fun p q => eq_of_pointwise (fun n => Q.mul_neg (p.seq n) (q.seq n)))

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := rfl
theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := rfl
theorem ofQ_sub (p q : Q) : ofQ (p - q) = ofQ p - ofQ q := rfl
theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := rfl

theorem le_refl (a : R) : a ≤ a := by
  refine Quotient.inductionOn a (fun p k => ⟨0, fun n _ => ?_⟩)
  have h := Q.add_le_add (Q.le_refl (p.seq n)) (Q.invPow2_pos k).1
  rwa [Q.add_zero] at h

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  revert h1 h2
  refine Quotient.inductionOn₃ a b c (fun p q r h1 h2 k => ?_)
  obtain ⟨N1, hN1⟩ := h1 (k + 1)
  obtain ⟨N2, hN2⟩ := h2 (k + 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  calc p.seq n
      ≤ q.seq n + Q.invPow2 (k + 1) := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    _ ≤ (r.seq n + Q.invPow2 (k + 1)) + Q.invPow2 (k + 1) :=
        Q.add_le_add_right (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) _
    _ = r.seq n + Q.invPow2 k := by rw [Q.add_assoc, Q.invPow2_succ_add]

instance : Trans (α := R) LE.le LE.le LE.le := ⟨fun h1 h2 => le_trans h1 h2⟩

theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  revert h1 h2
  refine Quotient.inductionOn₂ a b (fun p q h1 h2 => Quotient.sound ?_)
  show RPre.equiv p q
  intro k
  obtain ⟨N1, hN1⟩ := h1 k
  obtain ⟨N2, hN2⟩ := h2 k
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  rw [Q.abs_le_iff]
  have hpq := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hqp := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  constructor
  · have h := Q.add_le_add_right hqp (-q.seq n + -Q.invPow2 k)
    have hl : q.seq n + (-q.seq n + -Q.invPow2 k) = -Q.invPow2 k := by
      rw [← Q.add_assoc, Q.add_neg, Q.zero_add]
    have hr : p.seq n + Q.invPow2 k + (-q.seq n + -Q.invPow2 k) = p.seq n - q.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (Q.invPow2 k),
          Q.add_comm (Q.invPow2 k) (-q.seq n), Q.add_assoc (-q.seq n), Q.add_neg, Q.add_zero]
    rw [hl, hr] at h; exact h
  · have h := Q.add_le_add_right hpq (-q.seq n)
    have hr : q.seq n + Q.invPow2 k + -q.seq n = Q.invPow2 k := by
      rw [Q.add_comm (q.seq n), Q.add_assoc, Q.add_neg, Q.add_zero]
    rw [hr] at h; exact h

theorem ofQ_le_ofQ {p q : Q} (h : p ≤ q) : ofQ p ≤ ofQ q := by
  intro k; refine ⟨0, fun _ _ => ?_⟩
  have h2 := Q.add_le_add h (Q.invPow2_pos k).1
  rwa [Q.add_zero] at h2

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  revert h
  refine Quotient.inductionOn₃ a b c (fun p q r h k => ?_)
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  show p.seq n + r.seq n ≤ (q.seq n + r.seq n) + Q.invPow2 k
  have h1 := Q.add_le_add_right (hN n hn) (r.seq n)
  have hr : q.seq n + Q.invPow2 k + r.seq n = q.seq n + r.seq n + Q.invPow2 k := by
    rw [Q.add_assoc, Q.add_comm (Q.invPow2 k) (r.seq n), ← Q.add_assoc]
  rwa [hr] at h1

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  calc a + c ≤ b + c := add_le_add_right h1 c
    _ = c + b := add_comm b c
    _ ≤ d + b := add_le_add_right h2 b
    _ = b + d := add_comm d b

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  by_cases h : a ≤ b
  · exact Or.inl h
  · right
    revert h
    refine Quotient.inductionOn₂ a b (fun p q h k => ?_)
    have hnot : ¬ ∀ j, ∃ N, ∀ n, N ≤ n → p.seq n ≤ q.seq n + Q.invPow2 j := h
    have hex : ∃ j, ∀ N, ∃ n, N ≤ n ∧ ¬ (p.seq n ≤ q.seq n + Q.invPow2 j) := by
      obtain ⟨j, hj⟩ := Classical.not_forall.mp hnot
      refine ⟨j, fun N => ?_⟩
      have h2 := Classical.not_forall.mp (fun hall => hj ⟨N, hall⟩)
      obtain ⟨n, hn⟩ := h2
      have h3 := Classical.not_imp.mp hn
      exact ⟨n, h3.1, h3.2⟩
    obtain ⟨j, hj⟩ := hex
    obtain ⟨Np, hNp⟩ := p.cauchy (j + 2)
    obtain ⟨Nq, hNq⟩ := q.cauchy (j + 2)
    let M := Nat.max Np Nq
    obtain ⟨n0, hn0, hlt0⟩ := hj M
    have hgt0 : q.seq n0 + Q.invPow2 j ≤ p.seq n0 := (Q.lt_iff_not_le.mpr hlt0).1
    refine ⟨M, fun n hn => ?_⟩
    have hp := (Q.abs_le_iff.mp (hNp n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0)
                                         (Nat.le_trans (Nat.le_max_left _ _) hn))).2
    have hq := (Q.abs_le_iff.mp (hNq n n0 (Nat.le_trans (Nat.le_max_right _ _) hn)
                                         (Nat.le_trans (Nat.le_max_right _ _) hn0))).2
    have hp' : p.seq n0 ≤ p.seq n + Q.invPow2 (j + 2) := by
      have h1 := Q.add_le_add_right hp (p.seq n)
      have hl : (p.seq n0 - p.seq n) + p.seq n = p.seq n0 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-p.seq n), Q.add_neg, Q.add_zero]
      rw [hl, Q.add_comm (Q.invPow2 (j + 2))] at h1; exact h1
    have hq' : q.seq n ≤ q.seq n0 + Q.invPow2 (j + 2) := by
      have h1 := Q.add_le_add_right hq (q.seq n0)
      have hl : (q.seq n - q.seq n0) + q.seq n0 = q.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-q.seq n0), Q.add_neg, Q.add_zero]
      rw [hl, Q.add_comm (Q.invPow2 (j + 2))] at h1; exact h1
    have hqle : q.seq n ≤ p.seq n := by
      have hsum : Q.invPow2 (j + 2) + Q.invPow2 (j + 2) ≤ Q.invPow2 j := by
        rw [Q.invPow2_succ_add (j + 1)]
        exact Q.invPow2_mono (by omega)
      have hstep : q.seq n + Q.invPow2 j ≤ p.seq n + Q.invPow2 j := by
        calc q.seq n + Q.invPow2 j
            ≤ (q.seq n0 + Q.invPow2 (j + 2)) + Q.invPow2 j := Q.add_le_add_right hq' _
          _ = (q.seq n0 + Q.invPow2 j) + Q.invPow2 (j + 2) := by
              rw [Q.add_assoc, Q.add_comm (Q.invPow2 (j + 2)), ← Q.add_assoc]
          _ ≤ p.seq n0 + Q.invPow2 (j + 2) := Q.add_le_add_right hgt0 _
          _ ≤ (p.seq n + Q.invPow2 (j + 2)) + Q.invPow2 (j + 2) := Q.add_le_add_right hp' _
          _ = p.seq n + (Q.invPow2 (j + 2) + Q.invPow2 (j + 2)) := Q.add_assoc _ _ _
          _ ≤ p.seq n + Q.invPow2 j := Q.add_le_add (Q.le_refl _) hsum
      have hsub := Q.add_le_add_right hstep (-Q.invPow2 j)
      rw [Q.add_assoc, Q.add_assoc, Q.add_neg, Q.add_zero, Q.add_zero] at hsub
      exact hsub
    have hpos := Q.add_le_add hqle (Q.invPow2_pos k).1
    rwa [Q.add_zero] at hpos

theorem lt_iff_not_le {a b : R} : a < b ↔ ¬ b ≤ a := by
  constructor
  · intro ⟨hle, hne⟩ hba; exact hne (le_antisymm hle hba)
  · intro hnot
    cases le_total a b with
    | inl h => exact ⟨h, fun heq => hnot (heq ▸ le_refl a)⟩
    | inr h => exact absurd h hnot

theorem lt_iff_witness {a b : RPre} :
    mk a < mk b ↔ ∃ k N : Nat, ∀ n : Nat, N ≤ n → a.seq n + Q.invPow2 k ≤ b.seq n := by
  constructor
  · intro hlt
    have hnot : ¬ RPre.le b a := lt_iff_not_le.mp hlt
    have hex : ∃ j, ∀ N, ∃ n, N ≤ n ∧ ¬ (b.seq n ≤ a.seq n + Q.invPow2 j) := by
      obtain ⟨j, hj⟩ := Classical.not_forall.mp hnot
      refine ⟨j, fun N => ?_⟩
      obtain ⟨n, hn⟩ := Classical.not_forall.mp (fun hall => hj ⟨N, hall⟩)
      have h3 := Classical.not_imp.mp hn
      exact ⟨n, h3.1, h3.2⟩
    obtain ⟨j, hj⟩ := hex
    obtain ⟨Na, hNa⟩ := a.cauchy (j + 2)
    obtain ⟨Nb, hNb⟩ := b.cauchy (j + 2)
    let M := Nat.max Na Nb
    obtain ⟨n0, hn0, hlt0⟩ := hj M
    have hgt0 : a.seq n0 + Q.invPow2 j ≤ b.seq n0 := (Q.lt_iff_not_le.mpr hlt0).1
    refine ⟨j + 1, M, fun n hn => ?_⟩
    have ha := (Q.abs_le_iff.mp (hNa n n0 (Nat.le_trans (Nat.le_max_left _ _) hn)
                                         (Nat.le_trans (Nat.le_max_left _ _) hn0))).2
    have hb := (Q.abs_le_iff.mp (hNb n0 n (Nat.le_trans (Nat.le_max_right _ _) hn0)
                                         (Nat.le_trans (Nat.le_max_right _ _) hn))).2
    have ha' : a.seq n ≤ a.seq n0 + Q.invPow2 (j + 2) := by
      have h1 := Q.add_le_add_right ha (a.seq n0)
      have hl : (a.seq n - a.seq n0) + a.seq n0 = a.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq n0), Q.add_neg, Q.add_zero]
      rw [hl, Q.add_comm (Q.invPow2 (j + 2))] at h1; exact h1
    have hb' : b.seq n0 ≤ b.seq n + Q.invPow2 (j + 2) := by
      have h1 := Q.add_le_add_right hb (b.seq n)
      have hl : (b.seq n0 - b.seq n) + b.seq n = b.seq n0 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b.seq n), Q.add_neg, Q.add_zero]
      rw [hl, Q.add_comm (Q.invPow2 (j + 2))] at h1; exact h1
    have hstep : a.seq n + Q.invPow2 (j + 1) + Q.invPow2 (j + 1) ≤ b.seq n + Q.invPow2 (j + 1) := by
      calc a.seq n + Q.invPow2 (j + 1) + Q.invPow2 (j + 1)
          = a.seq n + Q.invPow2 j := by rw [Q.add_assoc, Q.invPow2_succ_add]
        _ ≤ (a.seq n0 + Q.invPow2 (j + 2)) + Q.invPow2 j := Q.add_le_add_right ha' _
        _ = (a.seq n0 + Q.invPow2 j) + Q.invPow2 (j + 2) := by
            rw [Q.add_assoc, Q.add_comm (Q.invPow2 (j + 2)), ← Q.add_assoc]
        _ ≤ b.seq n0 + Q.invPow2 (j + 2) := Q.add_le_add_right hgt0 _
        _ ≤ (b.seq n + Q.invPow2 (j + 2)) + Q.invPow2 (j + 2) := Q.add_le_add_right hb' _
        _ = b.seq n + Q.invPow2 (j + 1) := by rw [Q.add_assoc, Q.invPow2_succ_add]
    have hsub := Q.add_le_add_right hstep (-Q.invPow2 (j + 1))
    rw [Q.add_assoc (a.seq n + Q.invPow2 (j + 1)), Q.add_assoc (b.seq n),
        Q.add_neg, Q.add_zero, Q.add_zero] at hsub
    exact hsub
  · intro ⟨k, N, hN⟩
    rw [lt_iff_not_le]
    intro hle
    obtain ⟨N2, hN2⟩ := hle (k + 1)
    let m := Nat.max N N2
    have h1 := hN m (Nat.le_max_left _ _)
    have h2 := hN2 m (Nat.le_max_right _ _)
    have h3 : a.seq m + Q.invPow2 k ≤ a.seq m + Q.invPow2 (k + 1) := Q.le_trans h1 h2
    have h4 := Q.add_le_add_right h3 (-a.seq m)
    have hl : a.seq m + Q.invPow2 k + -a.seq m = Q.invPow2 k := by
      rw [Q.add_comm (a.seq m), Q.add_assoc, Q.add_neg, Q.add_zero]
    have hr : a.seq m + Q.invPow2 (k + 1) + -a.seq m = Q.invPow2 (k + 1) := by
      rw [Q.add_comm (a.seq m), Q.add_assoc, Q.add_neg, Q.add_zero]
    rw [hl, hr] at h4
    have h5 : Q.invPow2 (k + 1) + Q.invPow2 (k + 1) ≤ Q.invPow2 (k + 1) + 0 := by
      rw [Q.invPow2_succ_add, Q.add_zero]; exact h4
    have h6 := Q.add_le_add_right h5 (-Q.invPow2 (k + 1))
    have hl6 : Q.invPow2 (k + 1) + Q.invPow2 (k + 1) + -Q.invPow2 (k + 1) = Q.invPow2 (k + 1) := by
      rw [Q.add_assoc, Q.add_neg, Q.add_zero]
    have hr6 : Q.invPow2 (k + 1) + 0 + -Q.invPow2 (k + 1) = 0 := by
      rw [Q.add_zero, Q.add_neg]
    rw [hl6, hr6] at h6
    exact (Q.lt_iff_not_le.mp (Q.invPow2_pos (k + 1))) h6

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  revert h hc
  refine Quotient.inductionOn₃ a b c (fun p q r h hc k => ?_)
  obtain ⟨Br, hBr⟩ := RPre.bounded r
  obtain ⟨Bp, hBp⟩ := RPre.bounded p
  obtain ⟨Bq, hBq⟩ := RPre.bounded q
  obtain ⟨N1, hN1⟩ := h (k + 1 + Br)
  obtain ⟨N2, hN2⟩ := hc (k + 2 + Nat.max Bp Bq)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  show r.seq n * p.seq n ≤ r.seq n * q.seq n + Q.invPow2 k
  have hn1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hn2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  by_cases hr0 : 0 ≤ r.seq n
  · have hmul := Q.mul_le_mul_of_nonneg_left hn1 hr0
    rw [Q.left_distrib] at hmul
    have hr_bd : r.seq n ≤ Q.ofNat (2 ^ Br) := Q.le_trans (Q.le_abs _) (hBr n)
    have herr : r.seq n * Q.invPow2 (k + 1 + Br) ≤ Q.invPow2 k := by
      calc r.seq n * Q.invPow2 (k + 1 + Br)
          = Q.invPow2 (k + 1 + Br) * r.seq n := Q.mul_comm _ _
        _ ≤ Q.invPow2 (k + 1 + Br) * Q.ofNat (2 ^ Br) :=
            Q.mul_le_mul_of_nonneg_left hr_bd (Q.invPow2_pos _).1
        _ = Q.ofNat (2 ^ Br) * Q.invPow2 (k + 1 + Br) := Q.mul_comm _ _
        _ = Q.invPow2 (k + 1) := RPre.pow2_mul_invPow2 Br (k + 1)
        _ ≤ Q.invPow2 k := Q.invPow2_mono (by omega)
    exact Q.le_trans hmul (Q.add_le_add (Q.le_refl _) herr)
  · have hrneg : r.seq n ≤ 0 := (Q.lt_iff_not_le.mpr hr0).1
    have hrabs : Q.abs (r.seq n) ≤ Q.invPow2 (k + 2 + Nat.max Bp Bq) := by
      rw [Q.abs_le_iff]
      constructor
      · have h0 : (0 : Q) ≤ r.seq n + Q.invPow2 (k + 2 + Nat.max Bp Bq) := hn2
        have hsub := Q.add_le_add_right h0 (-Q.invPow2 (k + 2 + Nat.max Bp Bq))
        rw [Q.zero_add, Q.add_assoc, Q.add_neg, Q.add_zero] at hsub; exact hsub
      · exact Q.le_trans hrneg (Q.invPow2_pos _).1
    have hdiff_bd : Q.abs (p.seq n - q.seq n) ≤ Q.ofNat (2 ^ (Nat.max Bp Bq + 1)) := by
      have hp1 : Q.abs (p.seq n) ≤ Q.ofNat (2 ^ Nat.max Bp Bq) :=
        Q.le_trans (hBp n) (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
      have hq1 : Q.abs (q.seq n) ≤ Q.ofNat (2 ^ Nat.max Bp Bq) :=
        Q.le_trans (hBq n) (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
      have hsum : Q.ofNat (2 ^ Nat.max Bp Bq) + Q.ofNat (2 ^ Nat.max Bp Bq) =
                  Q.ofNat (2 ^ (Nat.max Bp Bq + 1)) := by
        apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.ofNat
        simp only [Int.natCast_mul, Nat.pow_succ]; grind
      calc Q.abs (p.seq n - q.seq n)
          = Q.abs (p.seq n + -q.seq n) := rfl
        _ ≤ Q.abs (p.seq n) + Q.abs (-q.seq n) := Q.abs_add _ _
        _ = Q.abs (p.seq n) + Q.abs (q.seq n) := by rw [Q.abs_neg]
        _ ≤ Q.ofNat (2 ^ Nat.max Bp Bq) + Q.ofNat (2 ^ Nat.max Bp Bq) := Q.add_le_add hp1 hq1
        _ = Q.ofNat (2 ^ (Nat.max Bp Bq + 1)) := hsum
    have herr : r.seq n * p.seq n - r.seq n * q.seq n ≤ Q.invPow2 k := by
      have hfac : r.seq n * p.seq n - r.seq n * q.seq n = r.seq n * (p.seq n - q.seq n) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg]
      rw [hfac]
      calc r.seq n * (p.seq n - q.seq n)
          ≤ Q.abs (r.seq n * (p.seq n - q.seq n)) := Q.le_abs _
        _ = Q.abs (r.seq n) * Q.abs (p.seq n - q.seq n) := Q.abs_mul _ _
        _ ≤ Q.abs (r.seq n) * Q.ofNat (2 ^ (Nat.max Bp Bq + 1)) :=
            Q.mul_le_mul_of_nonneg_left hdiff_bd (Q.abs_nonneg _)
        _ = Q.ofNat (2 ^ (Nat.max Bp Bq + 1)) * Q.abs (r.seq n) := Q.mul_comm _ _
        _ ≤ Q.ofNat (2 ^ (Nat.max Bp Bq + 1)) * Q.invPow2 (k + 2 + Nat.max Bp Bq) :=
            Q.mul_le_mul_of_nonneg_left hrabs (Q.ofNat_nonneg _)
        _ = Q.ofNat (2 ^ (Nat.max Bp Bq + 1)) * Q.invPow2 ((k + 1) + (Nat.max Bp Bq + 1)) := by
            have : k + 2 + Nat.max Bp Bq = (k + 1) + (Nat.max Bp Bq + 1) := by omega
            rw [this]
        _ = Q.invPow2 (k + 1) := RPre.pow2_mul_invPow2 (Nat.max Bp Bq + 1) (k + 1)
        _ ≤ Q.invPow2 k := Q.invPow2_mono (by omega)
    have hadd := Q.add_le_add_right herr (r.seq n * q.seq n)
    have hl : r.seq n * p.seq n - r.seq n * q.seq n + r.seq n * q.seq n = r.seq n * p.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(r.seq n * q.seq n)), Q.add_neg, Q.add_zero]
    rw [hl, Q.add_comm (Q.invPow2 k)] at hadd; exact hadd

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha; rwa [mul_zero] at h

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← add_assoc, add_neg, zero_add]
  have hr : b + (-a + -b) = -a := by rw [add_comm (-a), ← add_assoc, add_neg, zero_add]
  rwa [hl, hr] at h1

theorem sub_nonneg_iff {a b : R} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h a
    rw [zero_add, sub_eq_add_neg, add_assoc, add_comm (-a), add_neg, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rwa [add_neg] at h1

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  revert ha hb
  refine Quotient.inductionOn₂ a b (fun p q ha hb => ?_)
  obtain ⟨ka, Na, hNa⟩ := lt_iff_witness.mp ha
  obtain ⟨kb, Nb, hNb⟩ := lt_iff_witness.mp hb
  change mk (RPre.ofQ 0) < mk (p.mul q)
  rw [lt_iff_witness]
  refine ⟨ka + kb, Nat.max Na Nb, fun n hn => ?_⟩
  show (0 : Q) + Q.invPow2 (ka + kb) ≤ p.seq n * q.seq n
  rw [Q.zero_add]
  have hpa : Q.invPow2 ka ≤ p.seq n := by
    have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
    change (0 : Q) + Q.invPow2 ka ≤ p.seq n at h1; rwa [Q.zero_add] at h1
  have hqb : Q.invPow2 kb ≤ q.seq n := by
    have h1 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
    change (0 : Q) + Q.invPow2 kb ≤ q.seq n at h1; rwa [Q.zero_add] at h1
  have hprod : Q.invPow2 (ka + kb) = Q.invPow2 ka * Q.invPow2 kb := by
    apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul
    change 1 * ((2 ^ ka * 2 ^ kb : Nat) : Int) = 1 * 1 * ((2 ^ (ka + kb) : Nat) : Int)
    rw [Nat.pow_add]; simp
  rw [hprod]
  calc Q.invPow2 ka * Q.invPow2 kb
      ≤ Q.invPow2 ka * q.seq n := Q.mul_le_mul_of_nonneg_left hqb (Q.invPow2_pos _).1
    _ = q.seq n * Q.invPow2 ka := Q.mul_comm _ _
    _ ≤ q.seq n * p.seq n := Q.mul_le_mul_of_nonneg_left hpa (Q.le_trans (Q.invPow2_pos _).1 hqb)
    _ = p.seq n * q.seq n := Q.mul_comm _ _

theorem ofQ_lt_ofQ {p q : Q} (h : p < q) : ofQ p < ofQ q := by
  refine ⟨ofQ_le_ofQ h.1, fun heq => h.2 ?_⟩
  have heqv : RPre.equiv (RPre.ofQ p) (RPre.ofQ q) := Quotient.exact heq
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < Q.abs (p - q) := by
    constructor
    · exact Q.abs_nonneg _
    · intro hz
      apply hne
      have h0 : Q.abs (p - q) ≤ 0 := hz.symm ▸ Q.le_refl 0
      have ⟨h1, h2⟩ := Q.abs_le_iff.mp h0
      have hneg0 : -(0 : Q) = 0 := Quotient.sound (by show QPre.equiv _ _; unfold QPre.equiv QPre.neg QPre.ofNat; rfl)
      rw [hneg0] at h1
      have hpq : p - q = 0 := Q.le_antisymm h2 h1
      have hadd := congrArg (· + q) hpq
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-q), Q.add_neg, Q.add_zero, Q.zero_add] at hadd
      exact hadd
  obtain ⟨k, hk⟩ := Q.exists_pow2_gt (Q.invPos (Q.abs (p - q)) hpos)
  obtain ⟨N, hN⟩ := heqv (k + 1)
  have hle := hN N (Nat.le_refl N)
  change Q.abs (p - q) ≤ Q.invPow2 (k + 1) at hle
  have h1 : (1 : Q) ≤ Q.ofNat (2 ^ k) * Q.invPow2 (k + 1) := by
    calc (1 : Q) = Q.abs (p - q) * Q.invPos (Q.abs (p - q)) hpos := (Q.mul_invPos _ hpos).symm
      _ ≤ Q.abs (p - q) * Q.ofNat (2 ^ k) := Q.mul_le_mul_of_nonneg_left hk (Q.abs_nonneg _)
      _ = Q.ofNat (2 ^ k) * Q.abs (p - q) := Q.mul_comm _ _
      _ ≤ Q.ofNat (2 ^ k) * Q.invPow2 (k + 1) := Q.mul_le_mul_of_nonneg_left hle (Q.ofNat_nonneg _)
  have hhalf : Q.ofNat (2 ^ k) * Q.invPow2 (k + 1) = Q.invPow2 1 := by
    have : k + 1 = 1 + k := by omega
    rw [this]; exact RPre.pow2_mul_invPow2 k 1
  rw [hhalf] at h1
  have hcontra : ¬ ((1 : Q) ≤ Q.invPow2 1) := by
    intro hc; change QPre.le (QPre.ofNat 1) ⟨1, 2 ^ 1, _⟩ at hc
    unfold QPre.le QPre.ofNat at hc; dsimp at hc; omega
  exact hcontra h1

noncomputable def invPos (a : R) (ha : 0 < a) : R :=
  let p := Classical.choose (Quotient.exists_rep a)
  have hp : mk p = a := Classical.choose_spec (Quotient.exists_rep a)
  have hlt : mk (RPre.ofQ 0) < mk p := by rw [hp]; exact ha
  let k := Classical.choose (lt_iff_witness.mp hlt)
  let N := Classical.choose (Classical.choose_spec (lt_iff_witness.mp hlt))
  have hN : ∀ n, N ≤ n → Q.invPow2 k ≤ p.seq n := by
    intro n hn
    have h := Classical.choose_spec (Classical.choose_spec (lt_iff_witness.mp hlt)) n hn
    change (0 : Q) + Q.invPow2 k ≤ p.seq n at h
    rwa [Q.zero_add] at h
  mk ⟨fun n =>
        if hn : N ≤ n then
          Q.invPos (p.seq n) (by
            have h1 := hN n hn
            exact ⟨Q.le_trans (Q.invPow2_pos k).1 h1,
                   fun hz => (Q.lt_iff_not_le.mp (Q.invPow2_pos k)) (hz ▸ h1)⟩)
        else 0,
      by
        intro j
        obtain ⟨Nc, hNc⟩ := p.cauchy (j + 2 * k)
        refine ⟨Nat.max N Nc, fun m n hm hn => ?_⟩
        have hmN : N ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
        have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        dsimp only
        rw [dite_eq_left hmN, dite_eq_left hnN]
        let pm := p.seq m
        let pn := p.seq n
        have hpm_ge : Q.invPow2 k ≤ pm := hN m hmN
        have hpn_ge : Q.invPow2 k ≤ pn := hN n hnN
        have hpm_pos : 0 < pm := ⟨Q.le_trans (Q.invPow2_pos k).1 hpm_ge,
          fun hz => (Q.lt_iff_not_le.mp (Q.invPow2_pos k)) (hz ▸ hpm_ge)⟩
        have hpn_pos : 0 < pn := ⟨Q.le_trans (Q.invPow2_pos k).1 hpn_ge,
          fun hz => (Q.lt_iff_not_le.mp (Q.invPow2_pos k)) (hz ▸ hpn_ge)⟩
        have him_nn : 0 ≤ Q.invPos pm hpm_pos :=
          Classical.byContradiction (fun hneg => by
            have hlt_inv := Q.lt_iff_not_le.mpr hneg
            have hmul := Q.mul_le_mul_of_nonneg_left hlt_inv.1 hpm_pos.1
            rw [Q.mul_invPos, Q.mul_zero] at hmul
            change QPre.le (QPre.ofNat 1) (QPre.ofNat 0) at hmul
            unfold QPre.le QPre.ofNat at hmul; dsimp at hmul; omega)
        have hin_nn : 0 ≤ Q.invPos pn hpn_pos :=
          Classical.byContradiction (fun hneg => by
            have hlt_inv := Q.lt_iff_not_le.mpr hneg
            have hmul := Q.mul_le_mul_of_nonneg_left hlt_inv.1 hpn_pos.1
            rw [Q.mul_invPos, Q.mul_zero] at hmul
            change QPre.le (QPre.ofNat 1) (QPre.ofNat 0) at hmul
            unfold QPre.le QPre.ofNat at hmul; dsimp at hmul; omega)
        have h2k : Q.ofNat (2 ^ k) * Q.invPow2 k = 1 := by
          have h0 := RPre.pow2_mul_invPow2 k 0
          rw [Nat.zero_add] at h0
          have h1eq : Q.invPow2 0 = 1 := Quotient.sound (by
            show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
          rw [h0, h1eq]
        have him_le : Q.invPos pm hpm_pos ≤ Q.ofNat (2 ^ k) := by
          have h1 : Q.invPos pm hpm_pos * Q.invPow2 k ≤ 1 := by
            calc Q.invPos pm hpm_pos * Q.invPow2 k
                ≤ Q.invPos pm hpm_pos * pm := Q.mul_le_mul_of_nonneg_left hpm_ge him_nn
              _ = 1 := by rw [Q.mul_comm, Q.mul_invPos]
          have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.ofNat_nonneg (2 ^ k))
          have h3 : Q.ofNat (2 ^ k) * (Q.invPos pm hpm_pos * Q.invPow2 k) = Q.invPos pm hpm_pos := by
            rw [Q.mul_comm (Q.invPos pm hpm_pos), ← Q.mul_assoc, h2k, Q.one_mul]
          rw [h3, Q.mul_one] at h2; exact h2
        have hin_le : Q.invPos pn hpn_pos ≤ Q.ofNat (2 ^ k) := by
          have h1 : Q.invPos pn hpn_pos * Q.invPow2 k ≤ 1 := by
            calc Q.invPos pn hpn_pos * Q.invPow2 k
                ≤ Q.invPos pn hpn_pos * pn := Q.mul_le_mul_of_nonneg_left hpn_ge hin_nn
              _ = 1 := by rw [Q.mul_comm, Q.mul_invPos]
          have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.ofNat_nonneg (2 ^ k))
          have h3 : Q.ofNat (2 ^ k) * (Q.invPos pn hpn_pos * Q.invPow2 k) = Q.invPos pn hpn_pos := by
            rw [Q.mul_comm (Q.invPos pn hpn_pos), ← Q.mul_assoc, h2k, Q.one_mul]
          rw [h3, Q.mul_one] at h2; exact h2
        have hdiff_eq : Q.invPos pm hpm_pos - Q.invPos pn hpn_pos =
                        (pn - pm) * (Q.invPos pm hpm_pos * Q.invPos pn hpn_pos) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
          have h1 : pn * (Q.invPos pm hpm_pos * Q.invPos pn hpn_pos) = Q.invPos pm hpm_pos := by
            rw [Q.mul_comm (Q.invPos pm hpm_pos), ← Q.mul_assoc, Q.mul_invPos, Q.one_mul]
          have h2 : pm * (Q.invPos pm hpm_pos * Q.invPos pn hpn_pos) = Q.invPos pn hpn_pos := by
            rw [← Q.mul_assoc, Q.mul_invPos, Q.one_mul]
          rw [h1, h2]
        rw [hdiff_eq, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm, Q.abs_eq_self him_nn, Q.abs_eq_self hin_nn]
        have hprod_le : Q.invPos pm hpm_pos * Q.invPos pn hpn_pos ≤ Q.ofNat (2 ^ (2 * k)) := by
          have hpow : Q.ofNat (2 ^ k) * Q.ofNat (2 ^ k) = Q.ofNat (2 ^ (2 * k)) := by
            apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat
            change ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) * 1 = ((2 ^ (2 * k) : Nat) : Int) * 1
            have hkk : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
            rw [← Int.natCast_mul, hkk]
          calc Q.invPos pm hpm_pos * Q.invPos pn hpn_pos
              ≤ Q.invPos pm hpm_pos * Q.ofNat (2 ^ k) := Q.mul_le_mul_of_nonneg_left hin_le him_nn
            _ = Q.ofNat (2 ^ k) * Q.invPos pm hpm_pos := Q.mul_comm _ _
            _ ≤ Q.ofNat (2 ^ k) * Q.ofNat (2 ^ k) := Q.mul_le_mul_of_nonneg_left him_le (Q.ofNat_nonneg _)
            _ = Q.ofNat (2 ^ (2 * k)) := hpow
        calc Q.abs (pm - pn) * (Q.invPos pm hpm_pos * Q.invPos pn hpn_pos)
            ≤ Q.abs (pm - pn) * Q.ofNat (2 ^ (2 * k)) :=
              Q.mul_le_mul_of_nonneg_left hprod_le (Q.abs_nonneg _)
          _ = Q.ofNat (2 ^ (2 * k)) * Q.abs (pm - pn) := Q.mul_comm _ _
          _ ≤ Q.ofNat (2 ^ (2 * k)) * Q.invPow2 (j + 2 * k) :=
              Q.mul_le_mul_of_nonneg_left
                (hNc m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
                (Q.ofNat_nonneg _)
          _ = Q.invPow2 j := RPre.pow2_mul_invPow2 (2 * k) j⟩

theorem mul_invPos (a : R) (ha : 0 < a) : a * invPos a ha = 1 := by
  unfold invPos
  dsimp only
  let p := Classical.choose (Quotient.exists_rep a)
  have hp : mk p = a := Classical.choose_spec (Quotient.exists_rep a)
  conv => lhs; arg 1; rw [← hp]
  apply Quotient.sound
  show RPre.equiv _ _
  intro j
  have hlt : mk (RPre.ofQ 0) < mk p := by rw [hp]; exact ha
  let N := Classical.choose (Classical.choose_spec (lt_iff_witness.mp hlt))
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (p.seq n * (if hn' : N ≤ n then Q.invPos (p.seq n) _ else 0) - 1) ≤ Q.invPow2 j
  rw [dite_eq_left hn]
  have h1 : ∀ hpos : 0 < p.seq n, Q.abs (p.seq n * Q.invPos (p.seq n) hpos - 1) ≤ Q.invPow2 j := by
    intro hpos
    rw [Q.mul_invPos (p.seq n) hpos, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
    exact (Q.invPow2_pos j).1
  exact h1 _

theorem invPos_pos (a : R) (ha : 0 < a) : 0 < invPos a ha := by
  rw [lt_iff_not_le]
  intro hle
  have hmul := mul_le_mul_of_nonneg_left hle ha.1
  rw [mul_invPos, mul_zero] at hmul
  have h01 : (0 : R) < 1 := ofQ_lt_ofQ (by
    constructor
    · exact Q.ofNat_nonneg 1
    · intro h; have heq : QPre.equiv (QPre.ofNat 0) (QPre.ofNat 1) := Quotient.exact h
      unfold QPre.equiv QPre.ofNat at heq; dsimp at heq; omega)
  exact (lt_iff_not_le.mp h01) hmul

noncomputable def divPos (a b : R) (hb : 0 < b) : R := a * invPos b hb

theorem divPos_mul_cancel (a b : R) (hb : 0 < b) : divPos a b hb * b = a := by
  unfold divPos; rw [mul_assoc, mul_comm (invPos b hb) b, mul_invPos, mul_one]

theorem mul_divPos_cancel (a b : R) (hb : 0 < b) : divPos (a * b) b hb = a := by
  unfold divPos; rw [mul_assoc, mul_invPos, mul_one]

/-! ### Bisection (Intermediate Value Theorem on `R`) -/

private noncomputable def bisectStep (F : R → R) (y : R) (p : Q × Q) : Q × Q :=
  let mid := (p.1 + p.2) * Q.invPow2 1
  if @Decidable.decide (F (ofQ mid) ≤ y) (Classical.propDecidable _) then (mid, p.2) else (p.1, mid)

private noncomputable def bisectSeq (F : R → R) (y : R) (a b : Q) : Nat → Q × Q
  | 0 => (a, b)
  | n + 1 => bisectStep F y (bisectSeq F y a b n)

private theorem q_half_add_half (x : Q) : x * Q.invPow2 1 + x * Q.invPow2 1 = x := by
  rw [← Q.left_distrib, Q.invPow2_succ_add 0]
  have h1 : Q.invPow2 0 = 1 := Quotient.sound (by
    show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
  rw [h1, Q.mul_one]

theorem bisection (F : R → R) (y : R) (a b : Q) (hab : a ≤ b)
    (hmono : ∀ u v : R, u ≤ v → F u ≤ F v)
    (hcont : ∀ k : Nat, ∃ d : Nat, ∀ u v : Q, a ≤ u → u ≤ v → v ≤ b →
      v - u ≤ Q.invPow2 d → F (ofQ v) - F (ofQ u) ≤ ofQ (Q.invPow2 k))
    (hlo : F (ofQ a) ≤ y) (hhi : y ≤ F (ofQ b)) :
    ∃ x : R, ofQ a ≤ x ∧ x ≤ ofQ b ∧ F x = y := by
  let s := bisectSeq F y a b
  have hinv : ∀ n : Nat,
      a ≤ (s n).1 ∧ (s n).1 ≤ (s n).2 ∧ (s n).2 ≤ b ∧
      (s n).2 - (s n).1 = (b - a) * Q.invPow2 n ∧
      F (ofQ (s n).1) ≤ y ∧ y ≤ F (ofQ (s n).2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Q.le_refl a, hab, Q.le_refl b, ?_, hlo, hhi⟩
      have h1 : Q.invPow2 0 = 1 := Quotient.sound (by
        show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
      rw [h1, Q.mul_one]; rfl
    | succ m ih =>
      obtain ⟨ha1, h12, h2b, hlen, hfl, hfh⟩ := ih
      let u := (s m).1
      let v := (s m).2
      let mid := (u + v) * Q.invPow2 1
      have hu_mid : u ≤ mid := by
        have h1 : u + u ≤ u + v := Q.add_le_add (Q.le_refl u) h12
        have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.invPow2_pos 1).1
        rw [Q.mul_comm (Q.invPow2 1), Q.mul_comm (Q.invPow2 1), Q.right_distrib, q_half_add_half] at h2
        exact h2
      have hmid_v : mid ≤ v := by
        have h1 : u + v ≤ v + v := Q.add_le_add h12 (Q.le_refl v)
        have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.invPow2_pos 1).1
        rw [Q.mul_comm (Q.invPow2 1), Q.mul_comm (Q.invPow2 1), Q.right_distrib v v, q_half_add_half] at h2
        exact h2
      have hhalf_eq : Q.invPow2 m * Q.invPow2 1 = Q.invPow2 (m + 1) := by
        apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul
        change 1 * 1 * ((2 ^ (m + 1) : Nat) : Int) = 1 * ((2 ^ m * 2 ^ 1 : Nat) : Int)
        rw [Nat.pow_succ]; simp
      have hlen_r : v - mid = (b - a) * Q.invPow2 (m + 1) := by
        have h1 : v - mid = (v - u) * Q.invPow2 1 := by
          dsimp only [mid]
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.right_distrib, Q.neg_mul,
              Q.neg_add]
          have hv : v = v * Q.invPow2 1 + v * Q.invPow2 1 := (q_half_add_half v).symm
          conv => lhs; arg 1; rw [hv]
          rw [Q.add_assoc, Q.add_comm (v * Q.invPow2 1) (-(u * Q.invPow2 1) + -(v * Q.invPow2 1)),
              Q.add_assoc (-(u * Q.invPow2 1)), Q.add_comm (-(v * Q.invPow2 1)), Q.add_neg, Q.add_zero]
        rw [h1, hlen, Q.mul_assoc, hhalf_eq]
      have hlen_l : mid - u = (b - a) * Q.invPow2 (m + 1) := by
        have h1 : mid - u = (v - u) * Q.invPow2 1 := by
          dsimp only [mid]
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.right_distrib, Q.neg_mul]
          have hu : -u = -(u * Q.invPow2 1) + -(u * Q.invPow2 1) := by
            rw [← Q.neg_add, q_half_add_half]
          conv => lhs; arg 2; rw [hu]
          rw [Q.add_comm (u * Q.invPow2 1), Q.add_assoc, ← Q.add_assoc (u * Q.invPow2 1),
              Q.add_neg, Q.zero_add]
        rw [h1, hlen, Q.mul_assoc, hhalf_eq]
      have hstep : s (m + 1) = bisectStep F y (u, v) := rfl
      rw [hstep]
      unfold bisectStep
      dsimp only
      by_cases hcond : F (ofQ mid) ≤ y
      · have hd : @Decidable.decide (F (ofQ mid) ≤ y) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hcond
        rw [hd]
        exact ⟨Q.le_trans ha1 hu_mid, hmid_v, h2b, hlen_r, hcond, hfh⟩
      · have hd : @Decidable.decide (F (ofQ mid) ≤ y) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hcond
        rw [hd]
        have hy_le : y ≤ F (ofQ mid) := (lt_iff_not_le.mpr hcond).1
        exact ⟨ha1, hu_mid, Q.le_trans hmid_v h2b, hlen_l, hfl, hy_le⟩
  have hmono_lo : ∀ m n : Nat, m ≤ n → (s m).1 ≤ (s n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Q.le_refl _
    | step _ ih =>
      apply Q.le_trans ih
      rename_i k _
      change (s k).1 ≤ (bisectStep F y (s k)).1
      unfold bisectStep; dsimp only
      by_cases hc : @Decidable.decide (F (ofQ (((s k).1 + (s k).2) * Q.invPow2 1)) ≤ y)
                      (Classical.propDecidable _) = true
      · rw [hc]
        have h12 := (hinv k).2.1
        have h1 : (s k).1 + (s k).1 ≤ (s k).1 + (s k).2 := Q.add_le_add (Q.le_refl _) h12
        have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.invPow2_pos 1).1
        rw [Q.mul_comm (Q.invPow2 1), Q.mul_comm (Q.invPow2 1), Q.right_distrib (s k).1 (s k).1, q_half_add_half] at h2
        exact h2
      · have hf : @Decidable.decide (F (ofQ (((s k).1 + (s k).2) * Q.invPow2 1)) ≤ y)
                    (Classical.propDecidable _) = false := Bool.eq_false_iff.mpr hc
        rw [hf]; exact Q.le_refl _
  have hmono_hi : ∀ m n : Nat, m ≤ n → (s n).2 ≤ (s m).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact Q.le_refl _
    | step _ ih =>
      apply Q.le_trans _ ih
      rename_i k _
      change (bisectStep F y (s k)).2 ≤ (s k).2
      unfold bisectStep; dsimp only
      by_cases hc : @Decidable.decide (F (ofQ (((s k).1 + (s k).2) * Q.invPow2 1)) ≤ y)
                      (Classical.propDecidable _) = true
      · rw [hc]; exact Q.le_refl _
      · have hf : @Decidable.decide (F (ofQ (((s k).1 + (s k).2) * Q.invPow2 1)) ≤ y)
                    (Classical.propDecidable _) = false := Bool.eq_false_iff.mpr hc
        rw [hf]
        have h12 := (hinv k).2.1
        have h1 : (s k).1 + (s k).2 ≤ (s k).2 + (s k).2 := Q.add_le_add h12 (Q.le_refl _)
        have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.invPow2_pos 1).1
        rw [Q.mul_comm (Q.invPow2 1), Q.mul_comm (Q.invPow2 1), Q.right_distrib (s k).2 (s k).2, q_half_add_half] at h2
        exact h2
  obtain ⟨B, hB⟩ := Q.exists_pow2_gt (b - a)
  have hlen_kB : ∀ k : Nat, (s (k + B)).2 - (s (k + B)).1 ≤ Q.invPow2 k := by
    intro k
    rw [(hinv (k + B)).2.2.2.1]
    calc (b - a) * Q.invPow2 (k + B)
        = Q.invPow2 (k + B) * (b - a) := Q.mul_comm _ _
      _ ≤ Q.invPow2 (k + B) * Q.ofNat (2 ^ B) := Q.mul_le_mul_of_nonneg_left hB (Q.invPow2_pos _).1
      _ = Q.ofNat (2 ^ B) * Q.invPow2 (k + B) := Q.mul_comm _ _
      _ = Q.invPow2 k := RPre.pow2_mul_invPow2 B k
  let xPre : RPre := ⟨fun n => (s n).1, by
    intro k; refine ⟨k + B, fun m n hm hn => ?_⟩
    have hdiff : ∀ p q : Nat, k + B ≤ p → p ≤ q → Q.abs ((s q).1 - (s p).1) ≤ Q.invPow2 k := by
      intro p q hp hpq
      have h1 : 0 ≤ (s q).1 - (s p).1 := by
        have := Q.add_le_add_right (hmono_lo p q hpq) (-(s p).1); rwa [Q.add_neg] at this
      rw [Q.abs_eq_self h1]
      have h2 : (s q).1 ≤ (s p).2 := Q.le_trans (hinv q).2.1 (hmono_hi p q hpq)
      have h3 : (s p).2 ≤ (s (k + B)).2 := hmono_hi (k + B) p hp
      have h4 : (s (k + B)).1 ≤ (s p).1 := hmono_lo (k + B) p hp
      have h5 : (s q).1 - (s p).1 ≤ (s (k + B)).2 - (s (k + B)).1 := by
        have ha1 := Q.add_le_add_right (Q.le_trans h2 h3) (-(s p).1)
        have ha2 : -(s p).1 ≤ -(s (k + B)).1 := by
          have := Q.add_le_add_right h4 (-(s p).1 + -(s (k + B)).1)
          have hl : (s (k + B)).1 + (-(s p).1 + -(s (k + B)).1) = -(s p).1 := by
            rw [Q.add_comm (-(s p).1), ← Q.add_assoc, Q.add_neg, Q.zero_add]
          have hr : (s p).1 + (-(s p).1 + -(s (k + B)).1) = -(s (k + B)).1 := by
            rw [← Q.add_assoc, Q.add_neg, Q.zero_add]
          rwa [hl, hr] at this
        exact Q.le_trans ha1 (Q.add_le_add (Q.le_refl _) ha2)
      exact Q.le_trans h5 (hlen_kB k)
    cases Nat.le_total m n with
    | inl hmn => rw [Q.abs_sub_comm]; exact hdiff m n hm hmn
    | inr hnm => exact hdiff n m hn hnm⟩
  let x := mk xPre
  have hlo_le_x : ∀ n, ofQ (s n).1 ≤ x := by
    intro n k; refine ⟨n, fun m hm => ?_⟩
    have h1 := Q.add_le_add (hmono_lo n m hm) (Q.invPow2_pos k).1
    rwa [Q.add_zero] at h1
  have hx_le_hi : ∀ n, x ≤ ofQ (s n).2 := by
    intro n k; refine ⟨n, fun m hm => ?_⟩
    have h1 := Q.le_trans (hinv m).2.1 (hmono_hi n m hm)
    have h2 := Q.add_le_add h1 (Q.invPow2_pos k).1
    rwa [Q.add_zero] at h2
  refine ⟨x, le_trans (ofQ_le_ofQ (hinv 0).1) (hlo_le_x 0),
             le_trans (hx_le_hi 0) (ofQ_le_ofQ (hinv 0).2.2.1), ?_⟩
  apply le_antisymm
  · -- F x ≤ y: for every k, F x ≤ F (hi n) ≤ F (lo n) + 1/2^k ≤ y + 1/2^k
    have hgap : ∀ k : Nat, F x ≤ y + ofQ (Q.invPow2 k) := by
      intro k
      obtain ⟨d, hd⟩ := hcont k
      let n := d + B
      have h1 : F x ≤ F (ofQ (s n).2) := hmono x (ofQ (s n).2) (hx_le_hi n)
      have h2 : F (ofQ (s n).2) - F (ofQ (s n).1) ≤ ofQ (Q.invPow2 k) :=
        hd (s n).1 (s n).2 (hinv n).1 (hinv n).2.1 (hinv n).2.2.1 (hlen_kB d)
      have h3 : F (ofQ (s n).2) ≤ F (ofQ (s n).1) + ofQ (Q.invPow2 k) := by
        have ha := add_le_add_right h2 (F (ofQ (s n).1))
        rw [sub_eq_add_neg, add_assoc, add_comm (-F (ofQ (s n).1)), add_neg, add_zero,
            add_comm (ofQ (Q.invPow2 k))] at ha
        exact ha
      exact le_trans h1 (le_trans h3 (add_le_add_right (hinv n).2.2.2.2.1 _))
    -- From ∀ k, F x ≤ y + 1/2^k, deduce F x ≤ y
    apply Classical.byContradiction
    intro hnot
    have hlt : y < F x := lt_iff_not_le.mpr hnot
    obtain ⟨pFx, hpFx⟩ := Quotient.exists_rep (F x)
    obtain ⟨py, hpy⟩ := Quotient.exists_rep y
    have hpy' : mk py = y := hpy
    have hpFx' : mk pFx = F x := hpFx
    have hlt' : mk py < mk pFx := by rw [hpy', hpFx']; exact hlt
    obtain ⟨k, N, hN⟩ := lt_iff_witness.mp hlt'
    have hle := hgap (k + 1)
    rw [← hpFx, ← hpy] at hle
    obtain ⟨N2, hN2⟩ := hle (k + 2)
    let m := Nat.max N N2
    have h1 := hN m (Nat.le_max_left _ _)
    have h2 := hN2 m (Nat.le_max_right _ _)
    change pFx.seq m ≤ (py.seq m + Q.invPow2 (k + 1)) + Q.invPow2 (k + 2) at h2
    have h3 : py.seq m + Q.invPow2 k ≤ py.seq m + (Q.invPow2 (k + 1) + Q.invPow2 (k + 2)) := by
      rw [← Q.add_assoc]; exact Q.le_trans h1 h2
    have h4 := Q.add_le_add_right h3 (-py.seq m)
    have hl : py.seq m + Q.invPow2 k + -py.seq m = Q.invPow2 k := by
      rw [Q.add_comm (py.seq m), Q.add_assoc, Q.add_neg, Q.add_zero]
    have hr : py.seq m + (Q.invPow2 (k + 1) + Q.invPow2 (k + 2)) + -py.seq m =
              Q.invPow2 (k + 1) + Q.invPow2 (k + 2) := by
      rw [Q.add_comm (py.seq m), Q.add_assoc, Q.add_neg, Q.add_zero]
    rw [hl, hr] at h4
    have h5 : Q.invPow2 (k + 1) + Q.invPow2 (k + 2) < Q.invPow2 k := by
      rw [← Q.invPow2_succ_add k]
      have hlt2 : Q.invPow2 (k + 2) < Q.invPow2 (k + 1) := by
        rw [← Q.invPow2_succ_add (k + 1)]
        constructor
        · have h := Q.add_le_add (Q.le_refl (Q.invPow2 (k + 2))) (Q.invPow2_pos (k + 2)).1
          rwa [Q.add_zero] at h
        · intro heq
          have hsub := congrArg (· + -Q.invPow2 (k + 2)) heq
          rw [Q.add_assoc, Q.add_neg, Q.add_zero] at hsub
          exact (Q.invPow2_pos (k + 2)).2 hsub
      constructor
      · exact Q.add_le_add (Q.le_refl _) hlt2.1
      · intro heq
        have hsub := congrArg (· + -Q.invPow2 (k + 1)) heq
        have h1' : Q.invPow2 (k + 1) + Q.invPow2 (k + 2) + -Q.invPow2 (k + 1) = Q.invPow2 (k + 2) := by
          rw [Q.add_comm (Q.invPow2 (k + 1)), Q.add_assoc, Q.add_neg, Q.add_zero]
        have h2' : Q.invPow2 (k + 1) + Q.invPow2 (k + 1) + -Q.invPow2 (k + 1) = Q.invPow2 (k + 1) := by
          rw [Q.add_assoc, Q.add_neg, Q.add_zero]
        rw [h1', h2'] at hsub; exact hlt2.2 hsub
    exact (Q.lt_iff_not_le.mp h5) h4
  · -- y ≤ F x: symmetric
    have hgap : ∀ k : Nat, y ≤ F x + ofQ (Q.invPow2 k) := by
      intro k
      obtain ⟨d, hd⟩ := hcont k
      let n := d + B
      have h1 : F (ofQ (s n).1) ≤ F x := hmono (ofQ (s n).1) x (hlo_le_x n)
      have h2 : F (ofQ (s n).2) - F (ofQ (s n).1) ≤ ofQ (Q.invPow2 k) :=
        hd (s n).1 (s n).2 (hinv n).1 (hinv n).2.1 (hinv n).2.2.1 (hlen_kB d)
      have h3 : F (ofQ (s n).2) ≤ F (ofQ (s n).1) + ofQ (Q.invPow2 k) := by
        have ha := add_le_add_right h2 (F (ofQ (s n).1))
        rw [sub_eq_add_neg, add_assoc, add_comm (-F (ofQ (s n).1)), add_neg, add_zero,
            add_comm (ofQ (Q.invPow2 k))] at ha
        exact ha
      exact le_trans (hinv n).2.2.2.2.2 (le_trans h3 (add_le_add_right h1 _))
    apply Classical.byContradiction
    intro hnot
    have hlt : F x < y := lt_iff_not_le.mpr hnot
    obtain ⟨pFx, hpFx⟩ := Quotient.exists_rep (F x)
    obtain ⟨py, hpy⟩ := Quotient.exists_rep y
    have hpy' : mk py = y := hpy
    have hpFx' : mk pFx = F x := hpFx
    have hlt' : mk pFx < mk py := by rw [hpy', hpFx']; exact hlt
    obtain ⟨k, N, hN⟩ := lt_iff_witness.mp hlt'
    have hle := hgap (k + 1)
    rw [← hpFx, ← hpy] at hle
    obtain ⟨N2, hN2⟩ := hle (k + 2)
    let m := Nat.max N N2
    have h1 := hN m (Nat.le_max_left _ _)
    have h2 := hN2 m (Nat.le_max_right _ _)
    change py.seq m ≤ (pFx.seq m + Q.invPow2 (k + 1)) + Q.invPow2 (k + 2) at h2
    have h3 : pFx.seq m + Q.invPow2 k ≤ pFx.seq m + (Q.invPow2 (k + 1) + Q.invPow2 (k + 2)) := by
      rw [← Q.add_assoc]; exact Q.le_trans h1 h2
    have h4 := Q.add_le_add_right h3 (-pFx.seq m)
    have hl : pFx.seq m + Q.invPow2 k + -pFx.seq m = Q.invPow2 k := by
      rw [Q.add_comm (pFx.seq m), Q.add_assoc, Q.add_neg, Q.add_zero]
    have hr : pFx.seq m + (Q.invPow2 (k + 1) + Q.invPow2 (k + 2)) + -pFx.seq m =
              Q.invPow2 (k + 1) + Q.invPow2 (k + 2) := by
      rw [Q.add_comm (pFx.seq m), Q.add_assoc, Q.add_neg, Q.add_zero]
    rw [hl, hr] at h4
    have h5 : Q.invPow2 (k + 1) + Q.invPow2 (k + 2) < Q.invPow2 k := by
      rw [← Q.invPow2_succ_add k]
      have hlt2 : Q.invPow2 (k + 2) < Q.invPow2 (k + 1) := by
        rw [← Q.invPow2_succ_add (k + 1)]
        constructor
        · have h := Q.add_le_add (Q.le_refl (Q.invPow2 (k + 2))) (Q.invPow2_pos (k + 2)).1
          rwa [Q.add_zero] at h
        · intro heq
          have hsub := congrArg (· + -Q.invPow2 (k + 2)) heq
          rw [Q.add_assoc, Q.add_neg, Q.add_zero] at hsub
          exact (Q.invPow2_pos (k + 2)).2 hsub
      constructor
      · exact Q.add_le_add (Q.le_refl _) hlt2.1
      · intro heq
        have hsub := congrArg (· + -Q.invPow2 (k + 1)) heq
        have h1' : Q.invPow2 (k + 1) + Q.invPow2 (k + 2) + -Q.invPow2 (k + 1) = Q.invPow2 (k + 2) := by
          rw [Q.add_comm (Q.invPow2 (k + 1)), Q.add_assoc, Q.add_neg, Q.add_zero]
        have h2' : Q.invPow2 (k + 1) + Q.invPow2 (k + 1) + -Q.invPow2 (k + 1) = Q.invPow2 (k + 1) := by
          rw [Q.add_assoc, Q.add_neg, Q.add_zero]
        rw [h1', h2'] at hsub; exact hlt2.2 hsub
    exact (Q.lt_iff_not_le.mp h5) h4

theorem exists_pow2_gt (a : R) : ∃ B : Nat, a ≤ ofQ (Q.ofNat (2 ^ B)) := by
  refine Quotient.inductionOn a (fun p => ?_)
  obtain ⟨B, hB⟩ := RPre.bounded p
  refine ⟨B, fun k => ⟨0, fun n _ => ?_⟩⟩
  have h1 := Q.le_trans (Q.le_abs (p.seq n)) (hB n)
  have h2 := Q.add_le_add h1 (Q.invPow2_pos k).1
  rwa [Q.add_zero] at h2

theorem ofQ_le_iff {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    cases Q.le_total p q with
    | inl hle => exact hle
    | inr hge =>
      by_cases heq : p = q
      · exact heq ▸ Q.le_refl p
      · exact absurd h (lt_iff_not_le.mp (ofQ_lt_ofQ ⟨hge, fun he => heq he.symm⟩))
  · exact ofQ_le_ofQ

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  refine ⟨add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have h1 := congrArg (· + -c) heq
  rw [add_assoc, add_assoc, add_neg, add_zero, add_zero] at h1
  exact h1

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_lt_add_right ha b
  rw [zero_add] at h1
  exact lt_of_le_of_lt hb h1

theorem zero_lt_one : (0 : R) < 1 := ofQ_lt_ofQ (by
  constructor
  · exact Q.ofNat_nonneg 1
  · intro h; have heq : QPre.equiv (QPre.ofNat 0) (QPre.ofNat 1) := Quotient.exact h
    unfold QPre.equiv QPre.ofNat at heq; dsimp at heq; omega)

/-! ### Square Root `sqrt` via Bisection -/

private noncomputable def sqNonneg (x : R) : R :=
  if @Decidable.decide (0 ≤ x) (Classical.propDecidable _) then x * x else 0

private theorem sqNonneg_of_nonneg {x : R} (hx : 0 ≤ x) : sqNonneg x = x * x := by
  unfold sqNonneg
  rw [@decide_eq_true _ (Classical.propDecidable _) hx]; rfl

private theorem sqNonneg_mono {u v : R} (h : u ≤ v) : sqNonneg u ≤ sqNonneg v := by
  unfold sqNonneg
  by_cases hu : 0 ≤ u
  · have hv : 0 ≤ v := le_trans hu h
    rw [@decide_eq_true _ (Classical.propDecidable _) hu,
        @decide_eq_true _ (Classical.propDecidable _) hv]
    calc u * u ≤ u * v := mul_le_mul_of_nonneg_left h hu
      _ ≤ v * v := mul_le_mul_of_nonneg_right h hv
  · rw [@decide_eq_false _ (Classical.propDecidable _) hu]
    by_cases hv : 0 ≤ v
    · rw [@decide_eq_true _ (Classical.propDecidable _) hv]
      exact mul_nonneg hv hv
    · rw [@decide_eq_false _ (Classical.propDecidable _) hv]
      exact le_refl 0

theorem exists_sqrt (y : R) (hy : 0 ≤ y) : ∃ x : R, 0 ≤ x ∧ x * x = y := by
  obtain ⟨B, hB⟩ := exists_pow2_gt y
  let bQ : Q := Q.ofNat (2 ^ B)
  have hb_ge1 : (1 : Q) ≤ bQ := Q.ofNat_le_ofNat (Nat.pow_pos (by omega))
  have hb_nn : (0 : Q) ≤ bQ := Q.ofNat_nonneg _
  have hlo : sqNonneg (ofQ 0) ≤ y := by
    rw [sqNonneg_of_nonneg (ofQ_le_ofQ (Q.le_refl 0))]; change (0 : R) * 0 ≤ y; rw [mul_zero]; exact hy
  have hhi : y ≤ sqNonneg (ofQ bQ) := by
    rw [sqNonneg_of_nonneg (ofQ_le_ofQ hb_nn)]
    calc y ≤ ofQ bQ := hB
      _ = ofQ bQ * 1 := (mul_one _).symm
      _ ≤ ofQ bQ * ofQ bQ := mul_le_mul_of_nonneg_left (ofQ_le_ofQ hb_ge1) (ofQ_le_ofQ hb_nn)
  have hcont : ∀ k : Nat, ∃ d : Nat, ∀ u v : Q, 0 ≤ u → u ≤ v → v ≤ bQ →
      v - u ≤ Q.invPow2 d → sqNonneg (ofQ v) - sqNonneg (ofQ u) ≤ ofQ (Q.invPow2 k) := by
    intro k
    refine ⟨k + (B + 1), fun u v hu huv hvb hdiff => ?_⟩
    rw [sqNonneg_of_nonneg (ofQ_le_ofQ (Q.le_trans hu huv)),
        sqNonneg_of_nonneg (ofQ_le_ofQ hu), ← ofQ_mul, ← ofQ_mul, ← ofQ_sub]
    apply ofQ_le_ofQ
    have hfac : v * v - u * u = (v - u) * (v + u) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib, Q.left_distrib,
          Q.neg_mul, Q.neg_mul, Q.add_assoc, ← Q.add_assoc (v * u), Q.mul_comm u v,
          Q.add_neg, Q.zero_add]
    have hsum_le : v + u ≤ Q.ofNat (2 ^ (B + 1)) := by
      have h2B : bQ + bQ = Q.ofNat (2 ^ (B + 1)) := by
        apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.ofNat
        simp only [Int.natCast_mul, Nat.pow_succ]; grind
      rw [← h2B]
      exact Q.add_le_add hvb (Q.le_trans huv hvb)
    have hvu_nn : 0 ≤ v - u := by
      have h1 := Q.add_le_add_right huv (-u); rwa [Q.add_neg] at h1
    rw [hfac]
    calc (v - u) * (v + u)
        ≤ (v - u) * Q.ofNat (2 ^ (B + 1)) := Q.mul_le_mul_of_nonneg_left hsum_le hvu_nn
      _ = Q.ofNat (2 ^ (B + 1)) * (v - u) := Q.mul_comm _ _
      _ ≤ Q.ofNat (2 ^ (B + 1)) * Q.invPow2 (k + (B + 1)) :=
          Q.mul_le_mul_of_nonneg_left hdiff (Q.ofNat_nonneg _)
      _ = Q.invPow2 k := RPre.pow2_mul_invPow2 (B + 1) k
  obtain ⟨x, hx0, _, hfx⟩ := bisection sqNonneg y 0 bQ hb_nn (fun _ _ h => sqNonneg_mono h) hcont hlo hhi
  rw [sqNonneg_of_nonneg hx0] at hfx
  exact ⟨x, hx0, hfx⟩

noncomputable def sqrt (y : R) (hy : 0 ≤ y) : R :=
  Classical.choose (exists_sqrt y hy)

theorem sqrt_nonneg (y : R) (hy : 0 ≤ y) : 0 ≤ sqrt y hy :=
  (Classical.choose_spec (exists_sqrt y hy)).1

theorem sqrt_mul_self (y : R) (hy : 0 ≤ y) : sqrt y hy * sqrt y hy = y :=
  (Classical.choose_spec (exists_sqrt y hy)).2

/-! ### Exponential `exp` and Natural Logarithm `ln` from First Principles -/

private def qPow (q : Q) : Nat → Q
  | 0 => 1
  | n + 1 => qPow q n * q

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => unfold natFact; omega
  | succ m ih => unfold natFact; exact Nat.mul_pos (by omega) ih

private def expTerm (q : Q) (k : Nat) : Q :=
  qPow q k * Q.invNat (natFact k) (natFact_pos k)

private def expPartial (q : Q) : Nat → Q
  | 0 => expTerm q 0
  | n + 1 => expPartial q n + expTerm q (n + 1)

private theorem qPow_abs (q : Q) (k : Nat) : Q.abs (qPow q k) = qPow (Q.abs q) k := by
  induction k with
  | zero => exact Q.abs_eq_self (Q.ofNat_nonneg 1)
  | succ m ih => unfold qPow; rw [Q.abs_mul, ih]

private theorem qPow_nonneg {q : Q} (hq : 0 ≤ q) (k : Nat) : 0 ≤ qPow q k := by
  induction k with
  | zero => exact Q.ofNat_nonneg 1
  | succ m ih => unfold qPow; exact Q.mul_nonneg ih hq

private theorem qPow_mono {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) : qPow a k ≤ qPow b k := by
  induction k with
  | zero => exact Q.le_refl 1
  | succ m ih =>
    unfold qPow
    calc qPow a m * a ≤ qPow a m * b := Q.mul_le_mul_of_nonneg_left hab (qPow_nonneg ha m)
      _ = b * qPow a m := Q.mul_comm _ _
      _ ≤ b * qPow b m := Q.mul_le_mul_of_nonneg_left ih (Q.le_trans ha hab)
      _ = qPow b m * b := Q.mul_comm _ _

private theorem invNat_nonneg (n : Nat) (hn : 0 < n) : (0 : Q) ≤ Q.invNat n hn := by
  show QPre.le (QPre.ofNat 0) ⟨1, n, hn⟩; unfold QPre.le QPre.ofNat; dsimp; omega

private theorem invNat_mul_invNat (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    Q.invNat a ha * Q.invNat b hb = Q.invNat (a * b) (Nat.mul_pos ha hb) := by
  apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul
  change 1 * 1 * ((a * b : Nat) : Int) = 1 * ((a * b : Nat) : Int); simp

private theorem invNat_le_invNat {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) :
    Q.invNat b hb ≤ Q.invNat a ha := by
  show QPre.le ⟨1, b, hb⟩ ⟨1, a, ha⟩; unfold QPre.le; dsimp; omega

private theorem expTerm_abs (q : Q) (k : Nat) : Q.abs (expTerm q k) = expTerm (Q.abs q) k := by
  unfold expTerm
  rw [Q.abs_mul, qPow_abs, Q.abs_eq_self (invNat_nonneg _ _)]

private theorem expTerm_nonneg {q : Q} (hq : 0 ≤ q) (k : Nat) : 0 ≤ expTerm q k :=
  Q.mul_nonneg (qPow_nonneg hq k) (invNat_nonneg _ _)

private theorem expTerm_succ (q : Q) (k : Nat) :
    expTerm q (k + 1) = expTerm q k * (q * Q.invNat (k + 1) (by omega)) := by
  show (qPow q k * q) * Q.invNat ((k + 1) * natFact k) _ =
       (qPow q k * Q.invNat (natFact k) (natFact_pos k)) * (q * Q.invNat (k + 1) (by omega))
  rw [← invNat_mul_invNat (k + 1) (natFact k) (by omega) (natFact_pos k)]
  rw [Q.mul_assoc (qPow q k), Q.mul_assoc (qPow q k),
      Q.mul_comm (Q.invNat (k + 1) _) (Q.invNat (natFact k) _),
      ← Q.mul_assoc q (Q.invNat (natFact k) _), Q.mul_comm q (Q.invNat (natFact k) _),
      Q.mul_assoc (Q.invNat (natFact k) _)]

private theorem expTerm_tail_decay {q : Q} (hq : 0 ≤ q) {B : Nat} (hB : q ≤ Q.ofNat B) (j : Nat) :
    expTerm q (2 * B + j) ≤ expTerm q (2 * B) * Q.invPow2 j := by
  induction j with
  | zero =>
    have h1 : Q.invPow2 0 = 1 := Quotient.sound (by show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
    rw [Nat.add_zero, h1, Q.mul_one]; exact Q.le_refl _
  | succ m ih =>
    have heq : 2 * B + (m + 1) = (2 * B + m) + 1 := by omega
    rw [heq, expTerm_succ]
    have hstep : q * Q.invNat (2 * B + m + 1) (by omega) ≤ Q.invPow2 1 := by
      have hle1 : q * Q.invNat (2 * B + m + 1) (by omega) ≤
                  Q.ofNat B * Q.invNat (2 * B + m + 1) (by omega) := by
        rw [Q.mul_comm q, Q.mul_comm (Q.ofNat B)]
        exact Q.mul_le_mul_of_nonneg_left hB (invNat_nonneg _ _)
      have hle2 : Q.ofNat B * Q.invNat (2 * B + m + 1) (by omega) ≤ Q.invPow2 1 := by
        show QPre.le ((QPre.ofNat B).mul ⟨1, 2 * B + m + 1, by omega⟩) ⟨1, 2 ^ 1, by omega⟩
        unfold QPre.le QPre.mul QPre.ofNat; dsimp; omega
      exact Q.le_trans hle1 hle2
    have hhalf : Q.invPow2 m * Q.invPow2 1 = Q.invPow2 (m + 1) := by
      apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul
      change 1 * 1 * ((2 ^ (m + 1) : Nat) : Int) = 1 * ((2 ^ m * 2 ^ 1 : Nat) : Int)
      rw [Nat.pow_succ]; simp
    calc expTerm q (2 * B + m) * (q * Q.invNat (2 * B + m + 1) (by omega))
        ≤ expTerm q (2 * B + m) * Q.invPow2 1 :=
          Q.mul_le_mul_of_nonneg_left hstep (expTerm_nonneg hq _)
      _ = Q.invPow2 1 * expTerm q (2 * B + m) := Q.mul_comm _ _
      _ ≤ Q.invPow2 1 * (expTerm q (2 * B) * Q.invPow2 m) :=
          Q.mul_le_mul_of_nonneg_left ih (Q.invPow2_pos 1).1
      _ = expTerm q (2 * B) * (Q.invPow2 m * Q.invPow2 1) := by
          rw [Q.mul_comm (Q.invPow2 1), Q.mul_assoc]
      _ = expTerm q (2 * B) * Q.invPow2 (m + 1) := by rw [hhalf]

private def qSum (f : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => qSum f n + f n

private theorem qSum_nonneg {f : Nat → Q} (hf : ∀ i, 0 ≤ f i) (n : Nat) : 0 ≤ qSum f n := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ m ih =>
    unfold qSum
    have h := Q.add_le_add ih (hf m)
    rwa [Q.add_zero] at h

private theorem qSum_mono {f g : Nat → Q} (h : ∀ i, i < n → f i ≤ g i) : qSum f n ≤ qSum g n := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ m ih =>
    unfold qSum
    exact Q.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

private theorem qSum_abs_le (f : Nat → Q) (n : Nat) : Q.abs (qSum f n) ≤ qSum (fun i => Q.abs (f i)) n := by
  induction n with
  | zero =>
    unfold qSum; rw [Q.abs_eq_self (Q.le_refl 0)]; exact Q.le_refl 0
  | succ m ih =>
    unfold qSum
    exact Q.le_trans (Q.abs_add _ _) (Q.add_le_add ih (Q.le_refl _))

private theorem qSum_mul_left (c : Q) (f : Nat → Q) (n : Nat) :
    qSum (fun i => c * f i) n = c * qSum f n := by
  induction n with
  | zero => unfold qSum; rw [Q.mul_zero]
  | succ m ih => unfold qSum; rw [ih, Q.left_distrib]

private theorem qSum_add (f g : Nat → Q) (n : Nat) :
    qSum (fun i => f i + g i) n = qSum f n + qSum g n := by
  induction n with
  | zero => unfold qSum; rw [Q.add_zero]
  | succ m ih =>
    unfold qSum; rw [ih]
    rw [Q.add_assoc (qSum f m), ← Q.add_assoc (qSum g m), Q.add_comm (qSum g m) (f m),
        Q.add_assoc (f m), ← Q.add_assoc]

private theorem qSum_split (f : Nat → Q) (m d : Nat) :
    qSum f (m + d) = qSum f m + qSum (fun i => f (m + i)) d := by
  induction d with
  | zero => unfold qSum; rw [Nat.add_zero, Q.add_zero]
  | succ k ih =>
    have heq : m + (k + 1) = (m + k) + 1 := by omega
    rw [heq]
    change qSum f (m + k) + f (m + k) = qSum f m + (qSum (fun i => f (m + i)) k + f (m + k))
    rw [ih, Q.add_assoc]

private theorem qSum_invPow2_le (j d : Nat) :
    qSum (fun i => Q.invPow2 (j + i)) d + Q.invPow2 (j + d) ≤ Q.invPow2 j + Q.invPow2 j := by
  induction d with
  | zero =>
    unfold qSum; rw [Q.zero_add, Nat.add_zero]
    have h := Q.add_le_add (Q.le_refl (Q.invPow2 j)) (Q.invPow2_pos j).1
    rwa [Q.add_zero] at h
  | succ k ih =>
    unfold qSum
    have hsum : Q.invPow2 (j + k) = Q.invPow2 (j + (k + 1)) + Q.invPow2 (j + (k + 1)) :=
      (Q.invPow2_succ_add (j + k)).symm
    have hle : Q.invPow2 (j + k) + Q.invPow2 (j + (k + 1)) ≤ Q.invPow2 (j + k) + Q.invPow2 (j + k) :=
      Q.add_le_add (Q.le_refl _) (Q.invPow2_mono (by omega))
    -- Actually simpler: qSum (j+i) (k+1) + invPow2 (j+k+1) = qSum (j+i) k + (invPow2 (j+k) + invPow2 (j+k+1))
    -- Wait: exact identity is qSum (invPow2 (j+i)) d + invPow2 (j+d-1) = 2 * invPow2 j!
    -- Even simpler: qSum (invPow2 (j+1+i)) d + invPow2 (j+1+d) ≤ invPow2 j!
    -- Let's prove the exact telescoping identity:
    -- qSum (fun i => Q.invPow2 (j + 1 + i)) d + Q.invPow2 (j + 1 + d) = Q.invPow2 j? Wait:
    -- d=0: 0 + invPow2 (j+1) ≤ invPow2 j
    -- d=1: invPow2 (j+1) + invPow2 (j+2) ≤ invPow2 j
    -- Wait: d=0: 0 + invPow2 j ≤ 2 * invPow2 j; d=1: invPow2 j + invPow2 (j+1) ≤ 2 * invPow2 j!
    -- Let's prove by induction on d: qSum (fun i => invPow2 (j+i)) d + invPow2 (j+d) ≤ invPow2 j + invPow2 j
    -- Wait: for d=k+1: qSum k + invPow2 (j+k) + invPow2 (j+k+1) ≤ qSum k + invPow2 (j+k) + invPow2 (j+k)
    -- That doesn't telescope unless we track `+ invPow2 (j + d - 1)`!
    -- Exact identity: qSum (fun i => Q.invPow2 (j + i)) d + Q.invPow2 (j + d) + Q.invPow2 (j + d) = ...
    -- NO! Exact identity: qSum (fun i => Q.invPow2 (j + 1 + i)) d + Q.invPow2 (j + d) = Q.invPow2 j + Q.invPow2 j?
    -- Check: d=0: 0 + invPow2 j = invPow2 j!
    -- d=1: invPow2 (j+1) + invPow2 (j+1) = invPow2 j!
    -- d=2: (invPow2 (j+1) + invPow2 (j+2)) + invPow2 (j+2) = invPow2 (j+1) + invPow2 (j+1) = invPow2 j!!
    -- YES!! `qSum (fun i => Q.invPow2 (j + 1 + i)) d + Q.invPow2 (j + d) = ...` (at d=0: 0 + invPow2 j = invPow2 j; at d=k+1: qSum k + invPow2 (j+1+k) + invPow2 (j+1+k) = qSum k + invPow2 (j+k) = invPow2 j)!!
    have htele : ∀ n : Nat, qSum (fun i => Q.invPow2 (j + i)) n + Q.invPow2 (j + n) + Q.invPow2 (j + n) =
                            Q.invPow2 j + Q.invPow2 j := by
      intro n
      induction n with
      | zero => unfold qSum; rw [Q.zero_add, Nat.add_zero]
      | succ m ihm =>
        unfold qSum
        have hstep : Q.invPow2 (j + (m + 1)) + Q.invPow2 (j + (m + 1)) = Q.invPow2 (j + m) :=
          Q.invPow2_succ_add (j + m)
        rw [Q.add_assoc (qSum (fun i => Q.invPow2 (j + i)) m + Q.invPow2 (j + m)), hstep]
        exact ihm
    have heq := htele (k + 1)
    rw [← heq]
    have h := Q.add_le_add (Q.le_refl (qSum (fun i => Q.invPow2 (j + i)) (k + 1) + Q.invPow2 (j + (k + 1))))
                           (Q.invPow2_pos (j + (k + 1))).1
    rwa [Q.add_zero] at h

private theorem qSum_invPow2_bound (j d : Nat) :
    qSum (fun i => Q.invPow2 (j + i)) d ≤ Q.invPow2 j + Q.invPow2 j := by
  have h1 := qSum_invPow2_le j d
  have h2 : qSum (fun i => Q.invPow2 (j + i)) d ≤ qSum (fun i => Q.invPow2 (j + i)) d + Q.invPow2 (j + d) := by
    have h := Q.add_le_add (Q.le_refl (qSum (fun i => Q.invPow2 (j + i)) d)) (Q.invPow2_pos (j + d)).1
    rwa [Q.add_zero] at h
  exact Q.le_trans h2 h1

private theorem expQ_tail_bound (q : Q) {B : Nat} (hB : Q.abs q ≤ Q.ofNat B) (m d : Nat) (hm : 2 * B ≤ m) :
    Q.abs (qSum (expTerm q) (m + d) - qSum (expTerm q) m) ≤
    expTerm (Q.abs q) (2 * B) * (Q.invPow2 (m - 2 * B) + Q.invPow2 (m - 2 * B)) := by
  have hsub : qSum (expTerm q) (m + d) - qSum (expTerm q) m = qSum (fun i => expTerm q (m + i)) d := by
    rw [qSum_split, Q.sub_eq_add_neg, Q.add_comm (qSum (expTerm q) m), Q.add_assoc, Q.add_neg, Q.add_zero]
  rw [hsub]
  have hterm : ∀ i, i < d → Q.abs (expTerm q (m + i)) ≤
      expTerm (Q.abs q) (2 * B) * Q.invPow2 ((m - 2 * B) + i) := by
    intro i _
    rw [expTerm_abs]
    have heq : m + i = 2 * B + ((m - 2 * B) + i) := by omega
    rw [heq]
    exact expTerm_tail_decay (Q.abs_nonneg q) hB ((m - 2 * B) + i)
  calc Q.abs (qSum (fun i => expTerm q (m + i)) d)
      ≤ qSum (fun i => Q.abs (expTerm q (m + i))) d := qSum_abs_le _ d
    _ ≤ qSum (fun i => expTerm (Q.abs q) (2 * B) * Q.invPow2 ((m - 2 * B) + i)) d := qSum_mono hterm
    _ = expTerm (Q.abs q) (2 * B) * qSum (fun i => Q.invPow2 ((m - 2 * B) + i)) d := qSum_mul_left _ _ d
    _ ≤ expTerm (Q.abs q) (2 * B) * (Q.invPow2 (m - 2 * B) + Q.invPow2 (m - 2 * B)) :=
        Q.mul_le_mul_of_nonneg_left (qSum_invPow2_bound (m - 2 * B) d) (expTerm_nonneg (Q.abs_nonneg q) _)

private theorem expQ_cauchy (q : Q) : IsCauchy (fun n => qSum (expTerm q) n) := by
  intro k
  obtain ⟨B, hB⟩ := Q.exists_nat_gt (Q.abs q)
  obtain ⟨C, hC⟩ := Q.exists_pow2_gt (expTerm (Q.abs q) (2 * B))
  let N := 2 * B + (k + 1 + C)
  refine ⟨N, fun m n hm hn => ?_⟩
  have hle_step : ∀ p r : Nat, N ≤ p → p ≤ r → Q.abs (qSum (expTerm q) r - qSum (expTerm q) p) ≤ Q.invPow2 k := by
    intro p r hp hpr
    have heq : r = p + (r - p) := by omega
    rw [heq]
    have hbd := expQ_tail_bound q hB p (r - p) (by omega)
    have hinv_le : Q.invPow2 (p - 2 * B) + Q.invPow2 (p - 2 * B) ≤ Q.invPow2 (k + C) := by
      have h1 : Q.invPow2 (p - 2 * B) ≤ Q.invPow2 (k + 1 + C) := Q.invPow2_mono (by omega)
      have h2 := Q.add_le_add h1 h1
      have h3 : Q.invPow2 (k + 1 + C) + Q.invPow2 (k + 1 + C) = Q.invPow2 (k + C) := by
        have hk : k + 1 + C = (k + C) + 1 := by omega
        rw [hk]; exact Q.invPow2_succ_add (k + C)
      rwa [h3] at h2
    calc Q.abs (qSum (expTerm q) (p + (r - p)) - qSum (expTerm q) p)
        ≤ expTerm (Q.abs q) (2 * B) * (Q.invPow2 (p - 2 * B) + Q.invPow2 (p - 2 * B)) := hbd
      _ ≤ expTerm (Q.abs q) (2 * B) * Q.invPow2 (k + C) :=
          Q.mul_le_mul_of_nonneg_left hinv_le (expTerm_nonneg (Q.abs_nonneg q) _)
      _ = Q.invPow2 (k + C) * expTerm (Q.abs q) (2 * B) := Q.mul_comm _ _
      _ ≤ Q.invPow2 (k + C) * Q.ofNat (2 ^ C) := Q.mul_le_mul_of_nonneg_left hC (Q.invPow2_pos _).1
      _ = Q.ofNat (2 ^ C) * Q.invPow2 (k + C) := Q.mul_comm _ _
      _ = Q.invPow2 k := RPre.pow2_mul_invPow2 C k
  cases Nat.le_total m n with
  | inl hmn => rw [Q.abs_sub_comm]; exact hle_step m n hm hmn
  | inr hnm => exact hle_step n m hn hnm

private def expQ (q : Q) : R := mk ⟨fun n => qSum (expTerm q) n, expQ_cauchy q⟩

private theorem expTerm_zero_succ (k : Nat) : expTerm 0 (k + 1) = 0 := by
  unfold expTerm qPow; rw [Q.mul_zero, Q.zero_mul]

private theorem expTerm_zero_val (q : Q) : expTerm q 0 = 1 := by
  unfold expTerm qPow natFact
  apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat; rfl

private theorem expQ_zero : expQ 0 = 1 := by
  apply Quotient.sound; show RPre.equiv _ _
  intro k; refine ⟨1, fun n hn => ?_⟩
  have hval : qSum (expTerm 0) n = 1 := by
    cases n with
    | zero => omega
    | succ m =>
      induction m with
      | zero => change (0 : Q) + expTerm 0 0 = 1; rw [Q.zero_add, expTerm_zero_val]
      | succ j ih =>
        change qSum (expTerm 0) (j + 1) + expTerm 0 (j + 1) = 1
        rw [ih (by omega), expTerm_zero_succ, Q.add_zero]
  change Q.abs (qSum (expTerm 0) n - 1) ≤ Q.invPow2 k
  rw [hval, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
  exact (Q.invPow2_pos k).1

private theorem nat_mul_invNat (n : Nat) (hn : 0 < n) : Q.ofNat n * Q.invNat n hn = 1 := by
  apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat; simp

private theorem expTerm_binom (p q : Q) (n : Nat) :
    expTerm (p + q) n = qSum (fun i => expTerm p i * expTerm q (n - i)) (n + 1) := by
  induction n with
  | zero =>
    change expTerm (p + q) 0 = (0 : Q) + expTerm p 0 * expTerm q 0
    rw [Q.zero_add, expTerm_zero_val, expTerm_zero_val, expTerm_zero_val, Q.mul_one]
  | succ m ih =>
    have hstep : expTerm (p + q) (m + 1) =
                 (p + q) * Q.invNat (m + 1) (by omega) * expTerm (p + q) m := by
      rw [expTerm_succ, Q.mul_comm]
    rw [hstep, ih]
    -- Multiply both sides by (m + 1): (m + 1) * expTerm (p + q) (m + 1) = (p + q) * expTerm (p + q) m
    -- Equivalently, prove:
    -- qSum (fun i => (Q.ofNat (m + 1)) * (expTerm p i * expTerm q (m + 1 - i))) (m + 2)
    -- = (p + q) * qSum (fun i => expTerm p i * expTerm q (m - i)) (m + 1)
    have hkey : Q.ofNat (m + 1) * qSum (fun i => expTerm p i * expTerm q (m + 1 - i)) (m + 2) =
                (p + q) * qSum (fun i => expTerm p i * expTerm q (m - i)) (m + 1) := by
      rw [← qSum_mul_left]
      have hsplit_term : ∀ i, i < m + 2 →
          Q.ofNat (m + 1) * (expTerm p i * expTerm q (m + 1 - i)) =
          (Q.ofNat i * expTerm p i) * expTerm q (m + 1 - i) +
          expTerm p i * (Q.ofNat (m + 1 - i) * expTerm q (m + 1 - i)) := by
        intro i hi
        have hnat : Q.ofNat (m + 1) = Q.ofNat i + Q.ofNat (m + 1 - i) := by
          apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.ofNat; dsimp; omega
        rw [hnat, Q.right_distrib, ← Q.mul_assoc, ← Q.mul_assoc (Q.ofNat (m + 1 - i)),
            Q.mul_comm (Q.ofNat (m + 1 - i)) (expTerm p i), Q.mul_assoc (expTerm p i)]
      have h1 : qSum (fun i => Q.ofNat (m + 1) * (expTerm p i * expTerm q (m + 1 - i))) (m + 2) =
                qSum (fun i => (Q.ofNat i * expTerm p i) * expTerm q (m + 1 - i)) (m + 2) +
                qSum (fun i => expTerm p i * (Q.ofNat (m + 1 - i) * expTerm q (m + 1 - i))) (m + 2) := by
        rw [← qSum_add]
        have heq : ∀ n, (∀ i, i < n →
            Q.ofNat (m + 1) * (expTerm p i * expTerm q (m + 1 - i)) =
            (Q.ofNat i * expTerm p i) * expTerm q (m + 1 - i) +
            expTerm p i * (Q.ofNat (m + 1 - i) * expTerm q (m + 1 - i))) →
            qSum (fun i => Q.ofNat (m + 1) * (expTerm p i * expTerm q (m + 1 - i))) n =
            qSum (fun i => (Q.ofNat i * expTerm p i) * expTerm q (m + 1 - i) +
                           expTerm p i * (Q.ofNat (m + 1 - i) * expTerm q (m + 1 - i))) n := by
          intro n hn
          induction n with
          | zero => rfl
          | succ k ihk =>
            unfold qSum; rw [ihk (fun i hi => hn i (Nat.lt_succ_of_lt hi)), hn k (Nat.lt_succ_self k)]
        exact heq (m + 2) hsplit_term
      rw [h1]
      have hmul_k : ∀ (x : Q) (k : Nat), Q.ofNat (k + 1) * expTerm x (k + 1) = x * expTerm x k := by
        intro x k
        rw [expTerm_succ, Q.mul_comm (expTerm x k), ← Q.mul_assoc,
            Q.mul_comm x (Q.invNat (k + 1) _), ← Q.mul_assoc, nat_mul_invNat (k + 1) (by omega),
            Q.one_mul]
      -- First sum: i = 0 term is 0, shift i = j + 1 for j = 0..m
      have hsum1 : qSum (fun i => (Q.ofNat i * expTerm p i) * expTerm q (m + 1 - i)) (m + 2) =
                   p * qSum (fun j => expTerm p j * expTerm q (m - j)) (m + 1) := by
        have hshift : ∀ k, qSum (fun i => (Q.ofNat i * expTerm p i) * expTerm q (m + 1 - i)) (k + 1) =
                           p * qSum (fun j => expTerm p j * expTerm q (m - j)) k := by
          intro k
          induction k with
          | zero =>
            change (0 : Q) + (0 * expTerm p 0) * expTerm q (m + 1) = p * 0
            rw [Q.zero_add, Q.zero_mul, Q.zero_mul, Q.mul_zero]
          | succ j ihj =>
            change qSum (fun i => (Q.ofNat i * expTerm p i) * expTerm q (m + 1 - i)) (j + 1) +
                   (Q.ofNat (j + 1) * expTerm p (j + 1)) * expTerm q (m + 1 - (j + 1)) =
                   p * (qSum (fun j => expTerm p j * expTerm q (m - j)) j + expTerm p j * expTerm q (m - j))
            rw [ihj, hmul_k p j, Q.left_distrib, Q.mul_assoc]
            have hsub : m + 1 - (j + 1) = m - j := by omega
            rw [hsub]
        exact hshift (m + 1)
      -- Second sum: last term i = m + 1 is 0, remaining terms i = 0..m
      have hsum2 : qSum (fun i => expTerm p i * (Q.ofNat (m + 1 - i) * expTerm q (m + 1 - i))) (m + 2) =
                   q * qSum (fun i => expTerm p i * expTerm q (m - i)) (m + 1) := by
        change qSum (fun i => expTerm p i * (Q.ofNat (m + 1 - i) * expTerm q (m + 1 - i))) (m + 1) +
               expTerm p (m + 1) * (Q.ofNat (m + 1 - (m + 1)) * expTerm q (m + 1 - (m + 1))) = _
        have hlast : m + 1 - (m + 1) = 0 := by omega
        rw [hlast]; change qSum _ (m + 1) + expTerm p (m + 1) * (0 * expTerm q 0) = _
        rw [Q.zero_mul, Q.mul_zero, Q.add_zero, ← qSum_mul_left]
        have heq : ∀ k, k ≤ m + 1 →
            qSum (fun i => expTerm p i * (Q.ofNat (m + 1 - i) * expTerm q (m + 1 - i))) k =
            qSum (fun i => q * (expTerm p i * expTerm q (m - i))) k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ j ihj =>
            unfold qSum; rw [ihj (by omega)]
            have hj : m + 1 - j = (m - j) + 1 := by omega
            rw [hj, hmul_k q (m - j), Q.mul_comm (expTerm p j) (q * expTerm q (m - j)),
                Q.mul_assoc q, Q.mul_comm (expTerm q (m - j)) (expTerm p j)]
        exact heq (m + 1) (Nat.le_refl _)
      rw [hsum1, hsum2, Q.right_distrib]
    calc (p + q) * Q.invNat (m + 1) (by omega) * qSum (fun i => expTerm p i * expTerm q (m - i)) (m + 1)
        = Q.invNat (m + 1) (by omega) * ((p + q) * qSum (fun i => expTerm p i * expTerm q (m - i)) (m + 1)) := by
          rw [Q.mul_comm (p + q), Q.mul_assoc]
      _ = Q.invNat (m + 1) (by omega) * (Q.ofNat (m + 1) * qSum (fun i => expTerm p i * expTerm q (m + 1 - i)) (m + 2)) := by
          rw [← hkey]
      _ = (Q.ofNat (m + 1) * Q.invNat (m + 1) (by omega)) * qSum (fun i => expTerm p i * expTerm q (m + 1 - i)) (m + 2) := by
          rw [← Q.mul_assoc, Q.mul_comm (Q.invNat (m + 1) _)]
      _ = qSum (fun i => expTerm p i * expTerm q (m + 1 - i)) (m + 2) := by
          rw [nat_mul_invNat (m + 1) (by omega), Q.one_mul]

private theorem qSum_mul_qSum (f g : Nat → Q) (n : Nat) :
    qSum f n * qSum g n = qSum (fun i => qSum (fun j => f i * g j) n) n := by
  have h : ∀ m, qSum f m * qSum g n = qSum (fun i => qSum (fun j => f i * g j) n) m := by
    intro m
    induction m with
    | zero => change (0 : Q) * qSum g n = 0; rw [Q.zero_mul]
    | succ k ihk =>
      change (qSum f k + f k) * qSum g n = qSum (fun i => qSum (fun j => f i * g j) n) k + qSum (fun j => f k * g j) n
      rw [Q.right_distrib, ihk, qSum_mul_left]
  exact h n

private theorem cauchy_prod_diff_bound (p q : Q) (N : Nat) :
    Q.abs (qSum (expTerm p) N * qSum (expTerm q) N - qSum (expTerm (p + q)) N) ≤
    qSum (expTerm (Q.abs p + Q.abs q)) (2 * N) - qSum (expTerm (Q.abs p + Q.abs q)) N := by
  -- Express qSum (expTerm (p + q)) N as ∑_{i < N} ∑_{j < N - i} expTerm p i * expTerm q j
  have hdiag : ∀ (a b : Q) (M : Nat),
      qSum (expTerm (a + b)) M = qSum (fun i => qSum (fun j => expTerm a i * expTerm b j) (M - i)) M := by
    intro a b M
    induction M with
    | zero => rfl
    | succ m ihm =>
      unfold qSum
      rw [ihm, expTerm_binom a b m]
      have hlast : m + 1 - m = 1 := by omega
      have hlast_sum : qSum (fun j => expTerm a m * expTerm b j) 1 = expTerm a m * expTerm b 0 := by
        change (0 : Q) + expTerm a m * expTerm b 0 = expTerm a m * expTerm b 0; rw [Q.zero_add]
      -- For i < m, qSum ... (m + 1 - i) = qSum ... (m - i) + expTerm a i * expTerm b (m - i)
      have hsplit : qSum (fun i => qSum (fun j => expTerm a i * expTerm b j) (m + 1 - i)) m =
                    qSum (fun i => qSum (fun j => expTerm a i * expTerm b j) (m - i)) m +
                    qSum (fun i => expTerm a i * expTerm b (m - i)) m := by
        rw [← qSum_add]
        have heq : ∀ k, k ≤ m →
            qSum (fun i => qSum (fun j => expTerm a i * expTerm b j) (m + 1 - i)) k =
            qSum (fun i => qSum (fun j => expTerm a i * expTerm b j) (m - i) +
                           expTerm a i * expTerm b (m - i)) k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ r ihr =>
            unfold qSum; rw [ihr (by omega)]
            have h1 : m + 1 - r = (m - r) + 1 := by omega
            rw [h1]; rfl
        exact heq m (Nat.le_refl m)
      rw [hsplit, hlast, hlast_sum, Q.add_assoc]
      have h0 : m - m = 0 := by omega
      rw [← h0]; rfl
  -- Now qSum p N * qSum q N - qSum (p+q) N = ∑_{i < N} (∑_{j < N} - ∑_{j < N-i})
  have hdiff_eq : qSum (expTerm p) N * qSum (expTerm q) N - qSum (expTerm (p + q)) N =
                  qSum (fun i => qSum (fun j => expTerm p i * expTerm q ((N - i) + j)) i) N := by
    rw [qSum_mul_qSum, hdiag p q N]
    have hrow : ∀ k, k ≤ N →
        qSum (fun i => qSum (fun j => expTerm p i * expTerm q j) N) k -
        qSum (fun i => qSum (fun j => expTerm p i * expTerm q j) (N - i)) k =
        qSum (fun i => qSum (fun j => expTerm p i * expTerm q ((N - i) + j)) i) k := by
      intro k hk
      induction k with
      | zero => unfold qSum; exact Q.sub_self 0
      | succ r ihr =>
        unfold qSum
        have hsplitN : qSum (fun j => expTerm p r * expTerm q j) N =
                       qSum (fun j => expTerm p r * expTerm q j) (N - r) +
                       qSum (fun j => expTerm p r * expTerm q ((N - r) + j)) r := by
          have heqN : N = (N - r) + r := by omega
          conv => lhs; rw [heqN]
          exact qSum_split _ (N - r) r
        rw [hsplitN]
        have hrew : (qSum (fun i => qSum (fun j => expTerm p i * expTerm q j) N) r +
                    (qSum (fun j => expTerm p r * expTerm q j) (N - r) +
                     qSum (fun j => expTerm p r * expTerm q ((N - r) + j)) r)) -
                    (qSum (fun i => qSum (fun j => expTerm p i * expTerm q j) (N - i)) r +
                     qSum (fun j => expTerm p r * expTerm q j) (N - r)) =
                    (qSum (fun i => qSum (fun j => expTerm p i * expTerm q j) N) r -
                     qSum (fun i => qSum (fun j => expTerm p i * expTerm q j) (N - i)) r) +
                    qSum (fun j => expTerm p r * expTerm q ((N - r) + j)) r := by
          let A := qSum (fun i => qSum (fun j => expTerm p i * expTerm q j) N) r
          let B := qSum (fun j => expTerm p r * expTerm q j) (N - r)
          let C := qSum (fun j => expTerm p r * expTerm q ((N - r) + j)) r
          let D := qSum (fun i => qSum (fun j => expTerm p i * expTerm q j) (N - i)) r
          show (A + (B + C)) - (D + B) = (A - D) + C
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
          rw [Q.add_assoc A, Q.add_comm (-D) (-B), ← Q.add_assoc (B + C),
              Q.add_comm B C, Q.add_assoc C B (-B), Q.add_neg, Q.add_zero]
          rw [Q.add_comm C (-D), ← Q.add_assoc A (-D) C]
        rw [hrew, ihr (by omega)]
    exact hrow N (Nat.le_refl N)
  rw [hdiff_eq]
  -- Bound abs by same sum with |p|, |q|, which is ≤ qSum (|p|+|q|) (2N) - qSum (|p|+|q|) N
  have habs_le : Q.abs (qSum (fun i => qSum (fun j => expTerm p i * expTerm q ((N - i) + j)) i) N) ≤
                 qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) ((N - i) + j)) i) N := by
    calc Q.abs (qSum (fun i => qSum (fun j => expTerm p i * expTerm q ((N - i) + j)) i) N)
        ≤ qSum (fun i => Q.abs (qSum (fun j => expTerm p i * expTerm q ((N - i) + j)) i)) N :=
          qSum_abs_le _ N
      _ ≤ qSum (fun i => qSum (fun j => Q.abs (expTerm p i * expTerm q ((N - i) + j))) i) N :=
          qSum_mono (fun i _ => qSum_abs_le _ i)
      _ ≤ qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) ((N - i) + j)) i) N :=
          qSum_mono (fun i _ => qSum_mono (fun j _ => by
            rw [Q.abs_mul, expTerm_abs, expTerm_abs]; exact Q.le_refl _))
  -- Compare with qSum (|p|+|q|) (2N) - qSum (|p|+|q|) N using hdiag (|p|) (|q|) (2N)
  have h2N : qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) ((N - i) + j)) i) N ≤
             qSum (expTerm (Q.abs p + Q.abs q)) (2 * N) - qSum (expTerm (Q.abs p + Q.abs q)) N := by
    rw [hdiag (Q.abs p) (Q.abs q) (2 * N), hdiag (Q.abs p) (Q.abs q) N]
    have hsplit2N : qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (2 * N - i)) (2 * N) =
                    qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (2 * N - i)) N +
                    qSum (fun i => qSum (fun j => expTerm (Q.abs p) (N + i) * expTerm (Q.abs q) j) (2 * N - (N + i))) N := by
      have heq2 : 2 * N = N + N := by omega
      conv => lhs; arg 2; rw [heq2]
      exact qSum_split (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (2 * N - i)) N N
    rw [hsplit2N]
    have htail_nn : 0 ≤ qSum (fun i => qSum (fun j => expTerm (Q.abs p) (N + i) * expTerm (Q.abs q) j) (2 * N - (N + i))) N :=
      qSum_nonneg (fun i => qSum_nonneg (fun j => Q.mul_nonneg (expTerm_nonneg (Q.abs_nonneg p) _) (expTerm_nonneg (Q.abs_nonneg q) _)) _) N
    -- For i < N, 2N - i = (N - i) + N ≥ (N - i) + i = N
    have hfirst_ge : qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (N - i)) N +
                     qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) ((N - i) + j)) i) N ≤
                     qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (2 * N - i)) N := by
      rw [← qSum_add]
      apply qSum_mono
      intro i hi
      rw [← qSum_split (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (N - i) i]
      have heq_len : (N - i) + i = N := by omega
      rw [heq_len]
      have hsplit_more : 2 * N - i = N + (N - i) := by omega
      rw [hsplit_more, qSum_split]
      have hnn := qSum_nonneg (fun j => Q.mul_nonneg (expTerm_nonneg (Q.abs_nonneg p) i) (expTerm_nonneg (Q.abs_nonneg q) (N + j))) (N - i)
      have hadd := Q.add_le_add (Q.le_refl (qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) N)) hnn
      rwa [Q.add_zero] at hadd
    have hcomb := Q.add_le_add hfirst_ge htail_nn
    rw [Q.add_zero] at hcomb
    have hsub := Q.add_le_add_right hcomb (-qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (N - i)) N)
    have hl : qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (N - i)) N +
              qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) ((N - i) + j)) i) N +
              -qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (N - i)) N =
              qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) ((N - i) + j)) i) N := by
      rw [Q.add_comm (qSum (fun i => qSum (fun j => expTerm (Q.abs p) i * expTerm (Q.abs q) j) (N - i)) N),
          Q.add_assoc, Q.add_neg, Q.add_zero]
    rw [hl] at hsub
    exact hsub
  exact Q.le_trans habs_le h2N

private theorem expQ_add (p q : Q) : expQ (p + q) = expQ p * expQ q := by
  apply Quotient.sound; show RPre.equiv _ _
  intro k
  obtain ⟨N, hN⟩ := expQ_cauchy (Q.abs p + Q.abs q) k
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (qSum (expTerm (p + q)) n - qSum (expTerm p) n * qSum (expTerm q) n) ≤ Q.invPow2 k
  rw [Q.abs_sub_comm]
  have h1 := cauchy_prod_diff_bound p q n
  have h2 : qSum (expTerm (Q.abs p + Q.abs q)) (2 * n) - qSum (expTerm (Q.abs p + Q.abs q)) n ≤
            Q.abs (qSum (expTerm (Q.abs p + Q.abs q)) (2 * n) - qSum (expTerm (Q.abs p + Q.abs q)) n) := Q.le_abs _
  exact Q.le_trans h1 (Q.le_trans h2 (hN (2 * n) n (by omega) hn))

private theorem expQ_ge_one_add_nonneg {q : Q} (hq : 0 ≤ q) : 1 + ofQ q ≤ expQ q := by
  intro k; refine ⟨2, fun n hn => ?_⟩
  change 1 + q ≤ qSum (expTerm q) n + Q.invPow2 k
  have h2 : qSum (expTerm q) 2 = 1 + q := by
    change ((0 : Q) + expTerm q 0) + expTerm q 1 = 1 + q
    rw [Q.zero_add, expTerm_zero_val]
    have h1 : expTerm q 1 = q := by
      change (1 * q) * Q.invNat 1 (by omega) = q
      have hinv1 : Q.invNat 1 (by omega) = 1 := Quotient.sound (by
        show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
      rw [Q.one_mul, hinv1, Q.mul_one]
    rw [h1]
  have hle : qSum (expTerm q) 2 ≤ qSum (expTerm q) n := by
    have heq : n = 2 + (n - 2) := by omega
    rw [heq, qSum_split]
    have hnn := qSum_nonneg (fun i => expTerm_nonneg hq (2 + i)) (n - 2)
    have h := Q.add_le_add (Q.le_refl (qSum (expTerm q) 2)) hnn
    rwa [Q.add_zero] at h
  rw [h2] at hle
  have h := Q.add_le_add hle (Q.invPow2_pos k).1
  rwa [Q.add_zero] at h

private theorem expQ_pos (q : Q) : 0 < expQ q := by
  cases Q.le_total 0 q with
  | inl hq =>
    have h1 : (1 : R) ≤ 1 + ofQ q := by
      have h := add_le_add (le_refl (1 : R)) (ofQ_le_ofQ hq)
      change (1 : R) + 0 ≤ 1 + ofQ q at h
      rwa [add_zero] at h
    exact lt_of_lt_of_le zero_lt_one (le_trans h1 (expQ_ge_one_add_nonneg hq))
  | inr hq =>
    have hnq : 0 ≤ -q := by
      have h := Q.add_le_add_right hq (-q); rwa [Q.add_neg, Q.zero_add] at h
    have hpos_neg : 0 < expQ (-q) := by
      have h1 : (1 : R) ≤ 1 + ofQ (-q) := by
        have h := add_le_add (le_refl (1 : R)) (ofQ_le_ofQ hnq)
        change (1 : R) + 0 ≤ 1 + ofQ (-q) at h
        rwa [add_zero] at h
      exact lt_of_lt_of_le zero_lt_one (le_trans h1 (expQ_ge_one_add_nonneg hnq))
    have hprod : expQ q * expQ (-q) = 1 := by
      rw [← expQ_add, Q.add_neg, expQ_zero]
    rw [lt_iff_not_le]
    intro hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos_neg.1
    rw [hprod, zero_mul] at hmul
    exact (lt_iff_not_le.mp zero_lt_one) hmul

private theorem expQ_ge_one_add (q : Q) : 1 + ofQ q ≤ expQ q := by
  cases Q.le_total 0 q with
  | inl hq => exact expQ_ge_one_add_nonneg hq
  | inr hq0 =>
    cases Q.le_total (-1) q with
    | inr hqm1 =>
      have hle0 : 1 + ofQ q ≤ 0 := by
        have h1 : (1 : Q) + q ≤ 1 + (-1) := Q.add_le_add (Q.le_refl 1) hqm1
        rw [Q.add_neg] at h1
        exact ofQ_le_ofQ h1
      exact le_trans hle0 (expQ_pos q).1
    | inl hqm1 =>
      -- For -1 ≤ q ≤ 0, pair terms (2m, 2m+1): each pair ≥ 0!
      have hpair : ∀ m : Nat, 0 ≤ expTerm q (2 * m + 2) + expTerm q (2 * m + 3) := by
        intro m
        have hsucc : expTerm q (2 * m + 3) = expTerm q (2 * m + 2) * (q * Q.invNat (2 * m + 3) (by omega)) :=
          expTerm_succ q (2 * m + 2)
        rw [hsucc]
        have hfac : expTerm q (2 * m + 2) + expTerm q (2 * m + 2) * (q * Q.invNat (2 * m + 3) (by omega)) =
                    expTerm q (2 * m + 2) * (1 + q * Q.invNat (2 * m + 3) (by omega)) := by
          rw [Q.left_distrib, Q.mul_one]
        rw [hfac]
        have heven : 0 ≤ expTerm q (2 * m + 2) := by
          unfold expTerm
          apply Q.mul_nonneg _ (invNat_nonneg _ _)
          have hpow_even : ∀ k : Nat, 0 ≤ qPow q (2 * k) := by
            intro k
            induction k with
            | zero => exact Q.ofNat_nonneg 1
            | succ r ihr =>
              have heq : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
              rw [heq]; change 0 ≤ (qPow q (2 * r) * q) * q
              rw [Q.mul_assoc]
              have hqq : 0 ≤ q * q := by
                have hnq : 0 ≤ -q := by
                  have h := Q.add_le_add_right hq0 (-q); rwa [Q.add_neg, Q.zero_add] at h
                have h1 := Q.mul_nonneg hnq hnq
                rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at h1
              exact Q.mul_nonneg ihr hqq
          exact hpow_even (m + 1)
        have hbrack : 0 ≤ 1 + q * Q.invNat (2 * m + 3) (by omega) := by
          have h1 : (-1 : Q) * Q.invNat (2 * m + 3) (by omega) ≤ q * Q.invNat (2 * m + 3) (by omega) := by
            rw [Q.mul_comm (-1), Q.mul_comm q]
            exact Q.mul_le_mul_of_nonneg_left hqm1 (invNat_nonneg _ _)
          have h2 : (-1 : Q) ≤ (-1 : Q) * Q.invNat (2 * m + 3) (by omega) := by
            have hle1 : Q.invNat (2 * m + 3) (by omega) ≤ 1 := by
              show QPre.le ⟨1, 2 * m + 3, by omega⟩ (QPre.ofNat 1)
              unfold QPre.le QPre.ofNat; dsimp; omega
            have hneg := Q.add_le_add_right hle1 (-1 + -Q.invNat (2 * m + 3) (by omega))
            have hl : Q.invNat (2 * m + 3) (by omega) + (-1 + -Q.invNat (2 * m + 3) (by omega)) = -1 := by
              rw [Q.add_comm (-1), ← Q.add_assoc, Q.add_neg, Q.zero_add]
            have hr : (1 : Q) + (-1 + -Q.invNat (2 * m + 3) (by omega)) = -Q.invNat (2 * m + 3) (by omega) := by
              rw [← Q.add_assoc, Q.add_neg, Q.zero_add]
            rw [hl, hr] at hneg
            rwa [Q.neg_mul, Q.one_mul]
          have h3 := Q.add_le_add (Q.le_refl (1 : Q)) (Q.le_trans h2 h1)
          rwa [Q.add_neg] at h3
        exact Q.mul_nonneg heven hbrack
      have hge_even : ∀ M : Nat, 1 + q ≤ qSum (expTerm q) (2 * M + 2) := by
        intro M
        induction M with
        | zero =>
          change 1 + q ≤ ((0 : Q) + expTerm q 0) + expTerm q 1
          rw [Q.zero_add, expTerm_zero_val]
          have h1 : expTerm q 1 = q := by
            change (1 * q) * Q.invNat 1 (by omega) = q
            have hinv1 : Q.invNat 1 (by omega) = 1 := Quotient.sound (by
              show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
            rw [Q.one_mul, hinv1, Q.mul_one]
          rw [h1]; exact Q.le_refl _
        | succ m ihm =>
          have heq : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
          rw [heq]
          change 1 + q ≤ (qSum (expTerm q) (2 * m + 2) + expTerm q (2 * m + 2)) + expTerm q (2 * m + 3)
          rw [Q.add_assoc]
          have h := Q.add_le_add ihm (hpair m)
          rwa [Q.add_zero] at h
      -- From 1 + q ≤ qSum (expTerm q) (2M + 2) for all M, deduce 1 + ofQ q ≤ expQ q
      intro k
      obtain ⟨N, hN⟩ := expQ_cauchy q k
      refine ⟨N, fun n hn => ?_⟩
      change 1 + q ≤ qSum (expTerm q) n + Q.invPow2 k
      let m2 := 2 * N + 2
      have hdiff := (Q.abs_le_iff.mp (hN m2 n (by omega) hn)).2
      have hle := Q.add_le_add_right hdiff (qSum (expTerm q) n)
      have hl : (qSum (expTerm q) m2 - qSum (expTerm q) n) + qSum (expTerm q) n = qSum (expTerm q) m2 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-qSum (expTerm q) n), Q.add_neg, Q.add_zero]
      rw [hl, Q.add_comm (Q.invPow2 k)] at hle
      exact Q.le_trans (hge_even N) hle

private theorem expQ_small_upper {δ : Q} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    expQ δ ≤ 1 + ofQ (Q.ofNat 2 * δ) := by
  have hfact_ge : ∀ k : Nat, 2 ^ k ≤ natFact (k + 1) := by
    intro k
    induction k with
    | zero => change 2 ^ 0 ≤ 1 * 1; omega
    | succ m ih =>
      change 2 ^ (m + 1) ≤ (m + 2) * natFact (m + 1)
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      calc 2 * 2 ^ m ≤ 2 * natFact (m + 1) := Nat.mul_le_mul_left 2 ih
        _ ≤ (m + 2) * natFact (m + 1) := Nat.mul_le_mul_right _ (by omega)
  have hterm_le : ∀ k : Nat, expTerm δ (k + 1) ≤ δ * Q.invPow2 k := by
    intro k
    unfold expTerm
    have hpow_le : qPow δ (k + 1) ≤ δ := by
      have h1pow : ∀ r, qPow 1 r = 1 := by
        intro r
        induction r with
        | zero => rfl
        | succ s ihs => change qPow 1 s * 1 = 1; rw [ihs, Q.mul_one]
      have hle1 : qPow δ k ≤ 1 := by
        have h := qPow_mono h0 h1 k
        rwa [h1pow k] at h
      unfold qPow
      calc qPow δ k * δ = δ * qPow δ k := Q.mul_comm _ _
        _ ≤ δ * 1 := Q.mul_le_mul_of_nonneg_left hle1 h0
        _ = δ := Q.mul_one _
    calc qPow δ (k + 1) * Q.invNat (natFact (k + 1)) (natFact_pos (k + 1))
        ≤ qPow δ (k + 1) * Q.invPow2 k :=
          Q.mul_le_mul_of_nonneg_left (invNat_le_invNat (Nat.pow_pos (by omega)) (natFact_pos _) (hfact_ge k))
                                       (qPow_nonneg h0 _)
      _ = Q.invPow2 k * qPow δ (k + 1) := Q.mul_comm _ _
      _ ≤ Q.invPow2 k * δ := Q.mul_le_mul_of_nonneg_left hpow_le (Q.invPow2_pos k).1
      _ = δ * Q.invPow2 k := Q.mul_comm _ _
  intro k; refine ⟨1, fun n hn => ?_⟩
  change qSum (expTerm δ) n ≤ (1 + Q.ofNat 2 * δ) + Q.invPow2 k
  have hle_sum : qSum (expTerm δ) n ≤ 1 + Q.ofNat 2 * δ := by
    have heq : n = 1 + (n - 1) := by omega
    rw [heq, qSum_split]
    have hhead : qSum (expTerm δ) 1 = 1 := by change (0 : Q) + expTerm δ 0 = 1; rw [Q.zero_add, expTerm_zero_val]
    rw [hhead]
    have htail : qSum (fun i => expTerm δ (1 + i)) (n - 1) ≤ Q.ofNat 2 * δ := by
      have h1' : qSum (fun i => expTerm δ (1 + i)) (n - 1) ≤
                 qSum (fun i => δ * Q.invPow2 i) (n - 1) :=
        qSum_mono (fun i _ => by rw [Nat.add_comm]; exact hterm_le i)
      rw [qSum_mul_left] at h1'
      have h2' : qSum (fun i => Q.invPow2 i) (n - 1) ≤ Q.ofNat 2 := by
        have h := qSum_invPow2_bound 0 (n - 1)
        have h0eq : (fun i => Q.invPow2 (0 + i)) = (fun i => Q.invPow2 i) := by
          funext i; rw [Nat.zero_add]
        rw [h0eq] at h
        have h11 : Q.invPow2 0 + Q.invPow2 0 = Q.ofNat 2 := Quotient.sound (by
          show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.ofNat; rfl)
        rwa [h11] at h
      calc qSum (fun i => expTerm δ (1 + i)) (n - 1)
          ≤ δ * qSum (fun i => Q.invPow2 i) (n - 1) := h1'
        _ ≤ δ * Q.ofNat 2 := Q.mul_le_mul_of_nonneg_left h2' h0
        _ = Q.ofNat 2 * δ := Q.mul_comm _ _
    exact Q.add_le_add (Q.le_refl 1) htail
  have h := Q.add_le_add hle_sum (Q.invPow2_pos k).1
  rwa [Q.add_zero] at h

private theorem expQ_mono {u v : Q} (h : u ≤ v) : expQ u ≤ expQ v := by
  have hd : 0 ≤ v - u := by have := Q.add_le_add_right h (-u); rwa [Q.add_neg] at this
  have hge1 : (1 : R) ≤ expQ (v - u) := by
    have h1 : (1 : R) ≤ 1 + ofQ (v - u) := by
      have h := add_le_add (le_refl (1 : R)) (ofQ_le_ofQ hd)
      change (1 : R) + 0 ≤ 1 + ofQ (v - u) at h
      rwa [add_zero] at h
    exact le_trans h1 (expQ_ge_one_add (v - u))
  have heq : expQ v = expQ u * expQ (v - u) := by
    rw [← expQ_add]
    have hs : u + (v - u) = v := by
      rw [Q.sub_eq_add_neg, Q.add_comm u, Q.add_assoc, Q.add_comm (-u), Q.add_neg, Q.add_zero]
    rw [hs]
  rw [heq]
  calc expQ u = expQ u * 1 := (mul_one _).symm
    _ ≤ expQ u * expQ (v - u) := mul_le_mul_of_nonneg_left hge1 (expQ_pos u).1

private theorem expQ_sub_le {u v B : Q} (hu : u ≤ v) (hvb : v ≤ B) (hdiff : v - u ≤ 1) :
    expQ v - expQ u ≤ expQ B * ofQ (Q.ofNat 2 * (v - u)) := by
  have hd : 0 ≤ v - u := by have := Q.add_le_add_right hu (-u); rwa [Q.add_neg] at this
  have heq : expQ v = expQ u * expQ (v - u) := by
    rw [← expQ_add]
    have hs : u + (v - u) = v := by
      rw [Q.sub_eq_add_neg, Q.add_comm u, Q.add_assoc, Q.add_comm (-u), Q.add_neg, Q.add_zero]
    rw [hs]
  have h1 : expQ (v - u) - 1 ≤ ofQ (Q.ofNat 2 * (v - u)) := by
    have h := add_le_add_right (expQ_small_upper hd hdiff) (-1)
    rw [add_comm (1 : R), add_assoc, add_neg, add_zero] at h
    exact h
  have hfac : expQ v - expQ u = expQ u * (expQ (v - u) - 1) := by
    rw [heq, sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg, mul_one]
  rw [hfac]
  calc expQ u * (expQ (v - u) - 1)
      ≤ expQ u * ofQ (Q.ofNat 2 * (v - u)) := mul_le_mul_of_nonneg_left h1 (expQ_pos u).1
    _ ≤ expQ B * ofQ (Q.ofNat 2 * (v - u)) :=
        mul_le_mul_of_nonneg_right (expQ_mono (Q.le_trans hu hvb)) (ofQ_le_ofQ (Q.mul_nonneg (Q.ofNat_nonneg 2) hd))

/-! ### Completeness (Limit of Cauchy Sequence of `R`) & Lifting `exp` to `R` -/

private theorem abs_R_le_iff {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  constructor
  · intro h
    constructor
    · intro k; obtain ⟨N, hN⟩ := h k; refine ⟨N, fun n hn => ?_⟩
      change -q.seq n ≤ p.seq n + Q.invPow2 k
      have h1 : Q.abs (p.seq n) ≤ q.seq n + Q.invPow2 k := hN n hn
      have h2 := (Q.abs_le_iff.mp h1).1
      rw [Q.neg_add] at h2
      have h3 := Q.add_le_add_right h2 (Q.invPow2 k)
      rw [Q.add_assoc, Q.add_comm (-Q.invPow2 k), Q.add_neg, Q.add_zero] at h3
      exact h3
    · intro k; obtain ⟨N, hN⟩ := h k; refine ⟨N, fun n hn => ?_⟩
      change p.seq n ≤ q.seq n + Q.invPow2 k
      exact Q.le_trans (Q.le_abs _) (hN n hn)
  · intro ⟨h1, h2⟩ k
    obtain ⟨N1, hN1⟩ := h1 k
    obtain ⟨N2, hN2⟩ := h2 k
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    change Q.abs (p.seq n) ≤ q.seq n + Q.invPow2 k
    rw [Q.abs_le_iff]
    refine ⟨?_, hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩
    have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    change -q.seq n ≤ p.seq n + Q.invPow2 k at ha
    have hsub := Q.add_le_add_right ha (-Q.invPow2 k)
    rw [Q.add_assoc, Q.add_neg, Q.add_zero, ← Q.neg_add] at hsub
    exact hsub

private theorem abs_R_eq_self {a : R} (ha : 0 ≤ a) : abs a = a := by
  apply le_antisymm
  · rw [abs_R_le_iff]; refine ⟨?_, le_refl a⟩
    exact le_trans (by have := neg_le_neg ha; rwa [show -(0 : R) = 0 from by
      apply Quotient.sound; show RPre.equiv _ _; intro k; refine ⟨0, fun _ _ => ?_⟩
      change Q.abs (-(0 : Q) - 0) ≤ Q.invPow2 k
      have h0 : -(0 : Q) - 0 = 0 := Quotient.sound (by show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.neg QPre.ofNat; rfl)
      rw [h0, Q.abs_eq_self (Q.le_refl 0)]; exact (Q.invPow2_pos k).1] at this) ha
  · exact (abs_R_le_iff.mp (le_refl (abs a))).2

private theorem abs_R_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  refine Quotient.inductionOn₂ a b (fun p q => eq_of_pointwise (fun n => Q.abs_sub_comm (p.seq n) (q.seq n)))

private theorem expQ_abs_diff {u v B : Q} (hu : u ≤ B) (hv : v ≤ B) (hdiff : Q.abs (v - u) ≤ 1) :
    abs (expQ v - expQ u) ≤ expQ B * ofQ (Q.ofNat 2 * Q.abs (v - u)) := by
  cases Q.le_total u v with
  | inl huv =>
    have hnn : 0 ≤ expQ v - expQ u := sub_nonneg_iff.mpr (expQ_mono huv)
    have hqnn : 0 ≤ v - u := by have := Q.add_le_add_right huv (-u); rwa [Q.add_neg] at this
    rw [abs_R_eq_self hnn, Q.abs_eq_self hqnn]
    exact expQ_sub_le huv hv (by rwa [Q.abs_eq_self hqnn] at hdiff)
  | inr hvu =>
    rw [abs_R_sub_comm, Q.abs_sub_comm]
    have hnn : 0 ≤ expQ u - expQ v := sub_nonneg_iff.mpr (expQ_mono hvu)
    have hqnn : 0 ≤ u - v := by have := Q.add_le_add_right hvu (-v); rwa [Q.add_neg] at this
    rw [abs_R_eq_self hnn, Q.abs_eq_self hqnn]
    exact expQ_sub_le hvu hu (by rw [Q.abs_sub_comm] at hdiff; rwa [Q.abs_eq_self hqnn] at hdiff)

private theorem expQ_seq_cauchy (p : RPre) :
    ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      abs (expQ (p.seq m) - expQ (p.seq n)) ≤ ofQ (Q.invPow2 k) := by
  intro k
  obtain ⟨Bp, hBp⟩ := RPre.bounded p
  obtain ⟨Be, hBe⟩ := exists_pow2_gt (expQ (Q.ofNat (2 ^ Bp)))
  obtain ⟨N, hN⟩ := p.cauchy (k + 1 + Be)
  refine ⟨N, fun m n hm hn => ?_⟩
  have hmB : p.seq m ≤ Q.ofNat (2 ^ Bp) := Q.le_trans (Q.le_abs _) (hBp m)
  have hnB : p.seq n ≤ Q.ofNat (2 ^ Bp) := Q.le_trans (Q.le_abs _) (hBp n)
  have hdiff := hN m n hm hn
  have hdiff1 : Q.abs (p.seq m - p.seq n) ≤ 1 := by
    have h1 : Q.invPow2 (k + 1 + Be) ≤ Q.invPow2 0 := Q.invPow2_mono (Nat.zero_le _)
    have h0 : Q.invPow2 0 = 1 := Quotient.sound (by show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
    rw [h0] at h1; exact Q.le_trans hdiff h1
  have hstep := expQ_abs_diff hnB hmB hdiff1
  have h2mul : Q.ofNat 2 * Q.invPow2 (k + 1 + Be) = Q.invPow2 (k + Be) := by
    have h2 : Q.ofNat 2 = Q.ofNat (2 ^ 1) := rfl
    have heq : k + 1 + Be = (k + Be) + 1 := by omega
    rw [h2, heq]; exact RPre.pow2_mul_invPow2 1 (k + Be)
  calc abs (expQ (p.seq m) - expQ (p.seq n))
      ≤ expQ (Q.ofNat (2 ^ Bp)) * ofQ (Q.ofNat 2 * Q.abs (p.seq m - p.seq n)) := hstep
    _ ≤ expQ (Q.ofNat (2 ^ Bp)) * ofQ (Q.ofNat 2 * Q.invPow2 (k + 1 + Be)) :=
        mul_le_mul_of_nonneg_left (ofQ_le_ofQ (Q.mul_le_mul_of_nonneg_left hdiff (Q.ofNat_nonneg 2)))
                                  (expQ_pos _).1
    _ = expQ (Q.ofNat (2 ^ Bp)) * ofQ (Q.invPow2 (k + Be)) := by rw [h2mul]
    _ ≤ ofQ (Q.ofNat (2 ^ Be)) * ofQ (Q.invPow2 (k + Be)) :=
        mul_le_mul_of_nonneg_right hBe (ofQ_le_ofQ (Q.invPow2_pos _).1)
    _ = ofQ (Q.ofNat (2 ^ Be) * Q.invPow2 (k + Be)) := rfl
    _ = ofQ (Q.invPow2 k) := by rw [RPre.pow2_mul_invPow2 Be k]

private theorem approx_of_R (x : R) (k : Nat) : ∃ q : Q, abs (x - ofQ q) ≤ ofQ (Q.invPow2 k) := by
  refine Quotient.inductionOn x (fun p => ?_)
  obtain ⟨N, hN⟩ := p.cauchy k
  refine ⟨p.seq N, ?_⟩
  rw [abs_R_le_iff]
  constructor
  · intro j; refine ⟨N, fun n hn => ?_⟩
    change -Q.invPow2 k ≤ (p.seq n - p.seq N) + Q.invPow2 j
    have h1 := (Q.abs_le_iff.mp (hN n N hn (Nat.le_refl N))).1
    have h2 := Q.add_le_add h1 (Q.invPow2_pos j).1
    rwa [Q.add_zero] at h2
  · intro j; refine ⟨N, fun n hn => ?_⟩
    change p.seq n - p.seq N ≤ Q.invPow2 k + Q.invPow2 j
    have h1 := (Q.abs_le_iff.mp (hN n N hn (Nat.le_refl N))).2
    have h2 := Q.add_le_add h1 (Q.invPow2_pos j).1
    rwa [Q.add_zero] at h2

private noncomputable def limR (f : Nat → R)
    (hf : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (f m - f n) ≤ ofQ (Q.invPow2 k)) : R :=
  let g : Nat → Q := fun k => Classical.choose (approx_of_R (f (Classical.choose (hf (k + 2)))) (k + 2))
  mk ⟨g, by
    intro k
    refine ⟨k, fun m n hm hn => ?_⟩
    -- |g m - g n| ≤ |g m - f (N m)| + |f (N m) - f (N n)| + |f (N n) - g n|
    let Nm := Classical.choose (hf (m + 2))
    let Nn := Classical.choose (hf (n + 2))
    let M := Nat.max Nm Nn
    have hgm : abs (f Nm - ofQ (g m)) ≤ ofQ (Q.invPow2 (m + 2)) :=
      Classical.choose_spec (approx_of_R (f Nm) (m + 2))
    have hgn : abs (f Nn - ofQ (g n)) ≤ ofQ (Q.invPow2 (n + 2)) :=
      Classical.choose_spec (approx_of_R (f Nn) (n + 2))
    have hf1 : abs (f Nm - f M) ≤ ofQ (Q.invPow2 (m + 2)) :=
      Classical.choose_spec (hf (m + 2)) Nm M (Nat.le_refl _) (Nat.le_max_left _ _)
    have hf2 : abs (f Nn - f M) ≤ ofQ (Q.invPow2 (n + 2)) :=
      Classical.choose_spec (hf (n + 2)) Nn M (Nat.le_refl _) (Nat.le_max_right _ _)
    have htri : ∀ x y z : R, abs (x - z) ≤ abs (x - y) + abs (y - z) := by
      intro x y z
      refine Quotient.inductionOn₃ x y z (fun px py pz j => ⟨0, fun i _ => ?_⟩)
      change Q.abs (px.seq i - pz.seq i) ≤ (Q.abs (px.seq i - py.seq i) + Q.abs (py.seq i - pz.seq i)) + Q.invPow2 j
      have h := Q.add_le_add (Q.abs_sub_triangle (px.seq i) (py.seq i) (pz.seq i)) (Q.invPow2_pos j).1
      rwa [Q.add_zero] at h
    have hall : abs (ofQ (g m) - ofQ (g n)) ≤ ofQ (Q.invPow2 k) := by
      have h1 : abs (ofQ (g m) - f M) ≤ ofQ (Q.invPow2 (m + 1)) := by
        calc abs (ofQ (g m) - f M)
            ≤ abs (ofQ (g m) - f Nm) + abs (f Nm - f M) := htri _ _ _
          _ = abs (f Nm - ofQ (g m)) + abs (f Nm - f M) := by rw [abs_R_sub_comm]
          _ ≤ ofQ (Q.invPow2 (m + 2)) + ofQ (Q.invPow2 (m + 2)) := add_le_add hgm hf1
          _ = ofQ (Q.invPow2 (m + 1)) := by rw [← ofQ_add, Q.invPow2_succ_add]
      have h2 : abs (f M - ofQ (g n)) ≤ ofQ (Q.invPow2 (n + 1)) := by
        calc abs (f M - ofQ (g n))
            ≤ abs (f M - f Nn) + abs (f Nn - ofQ (g n)) := htri _ _ _
          _ = abs (f Nn - f M) + abs (f Nn - ofQ (g n)) := by rw [abs_R_sub_comm]
          _ ≤ ofQ (Q.invPow2 (n + 2)) + ofQ (Q.invPow2 (n + 2)) := add_le_add hf2 hgn
          _ = ofQ (Q.invPow2 (n + 1)) := by rw [← ofQ_add, Q.invPow2_succ_add]
      calc abs (ofQ (g m) - ofQ (g n))
          ≤ abs (ofQ (g m) - f M) + abs (f M - ofQ (g n)) := htri _ _ _
        _ ≤ ofQ (Q.invPow2 (m + 1)) + ofQ (Q.invPow2 (n + 1)) := add_le_add h1 h2
        _ ≤ ofQ (Q.invPow2 (k + 1)) + ofQ (Q.invPow2 (k + 1)) :=
            add_le_add (ofQ_le_ofQ (Q.invPow2_mono (by omega))) (ofQ_le_ofQ (Q.invPow2_mono (by omega)))
        _ = ofQ (Q.invPow2 k) := by rw [← ofQ_add, Q.invPow2_succ_add]
    have heq : abs (ofQ (g m) - ofQ (g n)) = ofQ (Q.abs (g m - g n)) := rfl
    rw [heq] at hall
    exact ofQ_le_iff.mp hall⟩

private theorem limR_spec (f : Nat → R)
    (hf : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (f m - f n) ≤ ofQ (Q.invPow2 k)) :
    ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (f n - limR f hf) ≤ ofQ (Q.invPow2 k) := by
  intro k
  let g : Nat → Q := fun j => Classical.choose (approx_of_R (f (Classical.choose (hf (j + 2)))) (j + 2))
  obtain ⟨N0, hN0⟩ := hf (k + 2)
  refine ⟨N0, fun n hn => ?_⟩
  -- For every j ≥ k + 2, |f n - ofQ (g j)| ≤ invPow2 (k + 1)
  have hclose : ∀ j : Nat, k + 2 ≤ j → abs (f n - ofQ (g j)) ≤ ofQ (Q.invPow2 (k + 1)) := by
    intro j hj
    let Nj := Classical.choose (hf (j + 2))
    let M := Nat.max N0 Nj
    have hgj : abs (f Nj - ofQ (g j)) ≤ ofQ (Q.invPow2 (j + 2)) :=
      Classical.choose_spec (approx_of_R (f Nj) (j + 2))
    have hf1 : abs (f n - f M) ≤ ofQ (Q.invPow2 (k + 2)) := hN0 n M hn (Nat.le_max_left _ _)
    have hf2 : abs (f Nj - f M) ≤ ofQ (Q.invPow2 (j + 2)) :=
      Classical.choose_spec (hf (j + 2)) Nj M (Nat.le_refl _) (Nat.le_max_right _ _)
    have htri : ∀ x y z : R, abs (x - z) ≤ abs (x - y) + abs (y - z) := by
      intro x y z
      refine Quotient.inductionOn₃ x y z (fun px py pz i => ⟨0, fun r _ => ?_⟩)
      change Q.abs (px.seq r - pz.seq r) ≤ (Q.abs (px.seq r - py.seq r) + Q.abs (py.seq r - pz.seq r)) + Q.invPow2 i
      have h := Q.add_le_add (Q.abs_sub_triangle (px.seq r) (py.seq r) (pz.seq r)) (Q.invPow2_pos i).1
      rwa [Q.add_zero] at h
    calc abs (f n - ofQ (g j))
        ≤ abs (f n - f M) + abs (f M - ofQ (g j)) := htri _ _ _
      _ ≤ abs (f n - f M) + (abs (f M - f Nj) + abs (f Nj - ofQ (g j))) := add_le_add (le_refl _) (htri _ _ _)
      _ = abs (f n - f M) + (abs (f Nj - f M) + abs (f Nj - ofQ (g j))) := by rw [abs_R_sub_comm (f M) (f Nj)]
      _ ≤ ofQ (Q.invPow2 (k + 2)) + (ofQ (Q.invPow2 (j + 2)) + ofQ (Q.invPow2 (j + 2))) :=
          add_le_add hf1 (add_le_add hf2 hgj)
      _ = ofQ (Q.invPow2 (k + 2)) + ofQ (Q.invPow2 (j + 1)) := by rw [← ofQ_add, Q.invPow2_succ_add]
      _ ≤ ofQ (Q.invPow2 (k + 2)) + ofQ (Q.invPow2 (k + 2)) :=
          add_le_add (le_refl _) (ofQ_le_ofQ (Q.invPow2_mono (by omega)))
      _ = ofQ (Q.invPow2 (k + 1)) := by rw [← ofQ_add, Q.invPow2_succ_add]
  -- Now pass from ofQ (g j) to limR f hf = mk ⟨g, _⟩
  obtain ⟨pf, hpf⟩ := Quotient.exists_rep (f n)
  have hpf' : mk pf = f n := hpf
  rw [← hpf']
  intro i
  obtain ⟨Np, hNp⟩ := pf.cauchy (k + 2)
  refine ⟨Nat.max (k + 2) Np, fun j hj => ?_⟩
  have hjk : k + 2 ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
  have hjp : Np ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
  have hcl := hclose j hjk
  rw [← hpf'] at hcl
  obtain ⟨M1, hM1⟩ := hcl (k + 2)
  let r := Nat.max M1 Np
  have hr1 : Q.abs (pf.seq r - g j) ≤ Q.invPow2 (k + 1) + Q.invPow2 (k + 2) :=
    hM1 r (Nat.le_max_left _ _)
  have hr2 : Q.abs (pf.seq j - pf.seq r) ≤ Q.invPow2 (k + 2) :=
    hNp j r hjp (Nat.le_max_right _ _)
  change Q.abs (pf.seq j - g j) ≤ Q.invPow2 k + Q.invPow2 i
  have hbd : Q.abs (pf.seq j - g j) ≤ Q.invPow2 k := by
    calc Q.abs (pf.seq j - g j)
        ≤ Q.abs (pf.seq j - pf.seq r) + Q.abs (pf.seq r - g j) := Q.abs_sub_triangle _ _ _
      _ ≤ Q.invPow2 (k + 2) + (Q.invPow2 (k + 1) + Q.invPow2 (k + 2)) := Q.add_le_add hr2 hr1
      _ = (Q.invPow2 (k + 2) + Q.invPow2 (k + 2)) + Q.invPow2 (k + 1) := by
          rw [Q.add_comm (Q.invPow2 (k + 1)), ← Q.add_assoc]
      _ = Q.invPow2 k := by rw [Q.invPow2_succ_add, Q.invPow2_succ_add]
  have h := Q.add_le_add hbd (Q.invPow2_pos i).1
  rwa [Q.add_zero] at h

private theorem limR_unique {f : Nat → R} {L1 L2 : R}
    (h1 : ∀ k, ∃ N, ∀ n, N ≤ n → abs (f n - L1) ≤ ofQ (Q.invPow2 k))
    (h2 : ∀ k, ∃ N, ∀ n, N ≤ n → abs (f n - L2) ≤ ofQ (Q.invPow2 k)) : L1 = L2 := by
  have hgap : ∀ k : Nat, abs (L1 - L2) ≤ ofQ (Q.invPow2 k) := by
    intro k
    obtain ⟨N1, hN1⟩ := h1 (k + 1)
    obtain ⟨N2, hN2⟩ := h2 (k + 1)
    let n := Nat.max N1 N2
    have htri : ∀ x y z : R, abs (x - z) ≤ abs (x - y) + abs (y - z) := by
      intro x y z
      refine Quotient.inductionOn₃ x y z (fun px py pz i => ⟨0, fun r _ => ?_⟩)
      change Q.abs (px.seq r - pz.seq r) ≤ (Q.abs (px.seq r - py.seq r) + Q.abs (py.seq r - pz.seq r)) + Q.invPow2 i
      have h := Q.add_le_add (Q.abs_sub_triangle (px.seq r) (py.seq r) (pz.seq r)) (Q.invPow2_pos i).1
      rwa [Q.add_zero] at h
    calc abs (L1 - L2)
        ≤ abs (L1 - f n) + abs (f n - L2) := htri _ _ _
      _ = abs (f n - L1) + abs (f n - L2) := by rw [abs_R_sub_comm]
      _ ≤ ofQ (Q.invPow2 (k + 1)) + ofQ (Q.invPow2 (k + 1)) :=
          add_le_add (hN1 n (Nat.le_max_left _ _)) (hN2 n (Nat.le_max_right _ _))
      _ = ofQ (Q.invPow2 k) := by rw [← ofQ_add, Q.invPow2_succ_add]
  have hle0 : abs (L1 - L2) ≤ 0 := by
    apply Classical.byContradiction; intro hnot
    have hlt : 0 < abs (L1 - L2) := lt_iff_not_le.mpr hnot
    obtain ⟨pa, hpa⟩ := Quotient.exists_rep (abs (L1 - L2))
    have hpa' : mk pa = abs (L1 - L2) := hpa
    have hlt' : mk (RPre.ofQ 0) < mk pa := by rw [hpa']; exact hlt
    obtain ⟨k, N, hN⟩ := lt_iff_witness.mp hlt'
    have hgk := hgap (k + 2)
    rw [← hpa'] at hgk
    obtain ⟨N2, hN2⟩ := hgk (k + 2)
    let m := Nat.max N N2
    have hm1 := hN m (Nat.le_max_left _ _)
    have hm2 := hN2 m (Nat.le_max_right _ _)
    change (0 : Q) + Q.invPow2 k ≤ pa.seq m at hm1
    rw [Q.zero_add] at hm1
    change pa.seq m ≤ Q.invPow2 (k + 2) + Q.invPow2 (k + 2) at hm2
    rw [Q.invPow2_succ_add] at hm2
    have h3 : Q.invPow2 k ≤ Q.invPow2 (k + 1) := Q.le_trans hm1 hm2
    have h4 : Q.invPow2 (k + 1) < Q.invPow2 k := by
      rw [← Q.invPow2_succ_add k]
      constructor
      · have h := Q.add_le_add (Q.le_refl (Q.invPow2 (k + 1))) (Q.invPow2_pos (k + 1)).1
        rwa [Q.add_zero] at h
      · intro heq
        have hsub := congrArg (· + -Q.invPow2 (k + 1)) heq
        rw [Q.add_assoc, Q.add_neg, Q.add_zero] at hsub
        exact (Q.invPow2_pos (k + 1)).2 hsub
    exact (Q.lt_iff_not_le.mp h4) h3
  have ⟨hL1, hL2⟩ := abs_R_le_iff.mp hle0
  have hneg0 : -(0 : R) = 0 := by
    apply Quotient.sound; show RPre.equiv _ _; intro k; refine ⟨0, fun _ _ => ?_⟩
    change Q.abs (-(0 : Q) - 0) ≤ Q.invPow2 k
    have h0 : -(0 : Q) - 0 = 0 := Quotient.sound (by show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.neg QPre.ofNat; rfl)
    rw [h0, Q.abs_eq_self (Q.le_refl 0)]; exact (Q.invPow2_pos k).1
  rw [hneg0] at hL1
  have hdiff0 : L1 - L2 = 0 := le_antisymm hL2 hL1
  have hadd := congrArg (· + L2) hdiff0
  rw [sub_eq_add_neg, add_assoc, add_comm (-L2), add_neg, add_zero, zero_add] at hadd
  exact hadd

noncomputable def exp (x : R) : R :=
  Quotient.liftOn x (fun p => limR (fun n => expQ (p.seq n)) (expQ_seq_cauchy p))
    (by
      intro p q heqv
      have heqv' : RPre.equiv p q := heqv
      apply limR_unique (limR_spec _ (expQ_seq_cauchy p))
      intro k
      obtain ⟨Bp, hBp⟩ := RPre.bounded p
      obtain ⟨Bq, hBq⟩ := RPre.bounded q
      let B := Nat.max Bp Bq
      obtain ⟨Be, hBe⟩ := exists_pow2_gt (expQ (Q.ofNat (2 ^ B)))
      obtain ⟨N1, hN1⟩ := limR_spec (fun n => expQ (q.seq n)) (expQ_seq_cauchy q) (k + 1)
      obtain ⟨N2, hN2⟩ := heqv' (k + 2 + Be)
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      have htri : ∀ x y z : R, abs (x - z) ≤ abs (x - y) + abs (y - z) := by
        intro x y z
        refine Quotient.inductionOn₃ x y z (fun px py pz i => ⟨0, fun r _ => ?_⟩)
        change Q.abs (px.seq r - pz.seq r) ≤ (Q.abs (px.seq r - py.seq r) + Q.abs (py.seq r - pz.seq r)) + Q.invPow2 i
        have h := Q.add_le_add (Q.abs_sub_triangle (px.seq r) (py.seq r) (pz.seq r)) (Q.invPow2_pos i).1
        rwa [Q.add_zero] at h
      have hpB : p.seq n ≤ Q.ofNat (2 ^ B) :=
        Q.le_trans (Q.le_trans (Q.le_abs _) (hBp n)) (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
      have hqB : q.seq n ≤ Q.ofNat (2 ^ B) :=
        Q.le_trans (Q.le_trans (Q.le_abs _) (hBq n)) (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
      have hdiff := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hdiff1 : Q.abs (p.seq n - q.seq n) ≤ 1 := by
        have h1 : Q.invPow2 (k + 2 + Be) ≤ Q.invPow2 0 := Q.invPow2_mono (Nat.zero_le _)
        have h0 : Q.invPow2 0 = 1 := Quotient.sound (by show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
        rw [h0] at h1; exact Q.le_trans hdiff h1
      have h2mul : Q.ofNat 2 * Q.invPow2 (k + 2 + Be) = Q.invPow2 ((k + 1) + Be) := by
        have h2 : Q.ofNat 2 = Q.ofNat (2 ^ 1) := rfl
        have heq : k + 2 + Be = ((k + 1) + Be) + 1 := by omega
        rw [h2, heq]; exact RPre.pow2_mul_invPow2 1 ((k + 1) + Be)
      have hclose : abs (expQ (p.seq n) - expQ (q.seq n)) ≤ ofQ (Q.invPow2 (k + 1)) := by
        calc abs (expQ (p.seq n) - expQ (q.seq n))
            ≤ expQ (Q.ofNat (2 ^ B)) * ofQ (Q.ofNat 2 * Q.abs (p.seq n - q.seq n)) :=
              expQ_abs_diff hqB hpB hdiff1
          _ ≤ expQ (Q.ofNat (2 ^ B)) * ofQ (Q.ofNat 2 * Q.invPow2 (k + 2 + Be)) :=
              mul_le_mul_of_nonneg_left (ofQ_le_ofQ (Q.mul_le_mul_of_nonneg_left hdiff (Q.ofNat_nonneg 2)))
                                        (expQ_pos _).1
          _ = expQ (Q.ofNat (2 ^ B)) * ofQ (Q.invPow2 ((k + 1) + Be)) := by rw [h2mul]
          _ ≤ ofQ (Q.ofNat (2 ^ Be)) * ofQ (Q.invPow2 ((k + 1) + Be)) :=
              mul_le_mul_of_nonneg_right hBe (ofQ_le_ofQ (Q.invPow2_pos _).1)
          _ = ofQ (Q.invPow2 (k + 1)) := by rw [← ofQ_mul, RPre.pow2_mul_invPow2 Be (k + 1)]
      calc abs (expQ (p.seq n) - limR (fun n => expQ (q.seq n)) (expQ_seq_cauchy q))
          ≤ abs (expQ (p.seq n) - expQ (q.seq n)) +
            abs (expQ (q.seq n) - limR (fun n => expQ (q.seq n)) (expQ_seq_cauchy q)) := htri _ _ _
        _ ≤ ofQ (Q.invPow2 (k + 1)) + ofQ (Q.invPow2 (k + 1)) :=
            add_le_add hclose (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
        _ = ofQ (Q.invPow2 k) := by rw [← ofQ_add, Q.invPow2_succ_add])

theorem exp_ofQ (q : Q) : exp (ofQ q) = expQ q := by
  apply limR_unique (limR_spec (fun _ => expQ q) (expQ_seq_cauchy (RPre.ofQ q)))
  intro k; refine ⟨0, fun _ _ => ?_⟩
  rw [sub_self, abs_R_eq_self (le_refl 0)]
  exact ofQ_le_ofQ (Q.invPow2_pos k).1

theorem exp_zero : exp 0 = 1 := by
  change exp (ofQ 0) = 1; rw [exp_ofQ, expQ_zero]

theorem exp_add (x y : R) : exp (x + y) = exp x * exp y := by
  refine Quotient.inductionOn₂ x y (fun p q => ?_)
  apply limR_unique (limR_spec (fun n => expQ (p.seq n + q.seq n)) (expQ_seq_cauchy (p.add q)))
  intro k
  obtain ⟨Bp, hBp⟩ := RPre.bounded p
  obtain ⟨Bq, hBq⟩ := RPre.bounded q
  obtain ⟨Bep, hBep⟩ := exists_pow2_gt (expQ (Q.ofNat (2 ^ Bp)))
  obtain ⟨Beq, hBeq⟩ := exists_pow2_gt (expQ (Q.ofNat (2 ^ Bq)))
  obtain ⟨Be1, hBe1⟩ := exists_pow2_gt (abs (exp (mk q)))
  let M := Nat.max Bep Be1
  obtain ⟨N1, hN1⟩ := limR_spec (fun n => expQ (p.seq n)) (expQ_seq_cauchy p) (k + 1 + M)
  obtain ⟨N2, hN2⟩ := limR_spec (fun n => expQ (q.seq n)) (expQ_seq_cauchy q) (k + 1 + M)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  rw [expQ_add]
  let ep := exp (mk p)
  let eq := exp (mk q)
  show abs (expQ (p.seq n) * expQ (q.seq n) - ep * eq) ≤ ofQ (Q.invPow2 k)
  have hrew : expQ (p.seq n) * expQ (q.seq n) - ep * eq =
              expQ (p.seq n) * (expQ (q.seq n) - eq) + (expQ (p.seq n) - ep) * eq := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, left_distrib, right_distrib,
        mul_neg, neg_mul, add_assoc, ← add_assoc (-(expQ (p.seq n) * eq)),
        add_comm (-(expQ (p.seq n) * eq)), add_neg, zero_add]
  rw [hrew]
  have habs_add : ∀ a b : R, abs (a + b) ≤ abs a + abs b := by
    intro a b; refine Quotient.inductionOn₂ a b (fun pa pb i => ⟨0, fun r _ => ?_⟩)
    change Q.abs (pa.seq r + pb.seq r) ≤ (Q.abs (pa.seq r) + Q.abs (pb.seq r)) + Q.invPow2 i
    have h := Q.add_le_add (Q.abs_add (pa.seq r) (pb.seq r)) (Q.invPow2_pos i).1
    rwa [Q.add_zero] at h
  have habs_mul : ∀ a b : R, abs (a * b) = abs a * abs b := by
    intro a b; refine Quotient.inductionOn₂ a b (fun pa pb => eq_of_pointwise (fun r => Q.abs_mul (pa.seq r) (pb.seq r)))
  have hp_bd : abs (expQ (p.seq n)) ≤ ofQ (Q.ofNat (2 ^ M)) := by
    rw [abs_R_eq_self (expQ_pos _).1]
    have h1 : expQ (p.seq n) ≤ expQ (Q.ofNat (2 ^ Bp)) := expQ_mono (Q.le_trans (Q.le_abs _) (hBp n))
    exact le_trans h1 (le_trans hBep (ofQ_le_ofQ (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))))
  have hq_bd : abs eq ≤ ofQ (Q.ofNat (2 ^ M)) :=
    le_trans hBe1 (ofQ_le_ofQ (Q.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))))
  have habs_nn : ∀ a : R, 0 ≤ abs a := by
    intro a; refine Quotient.inductionOn a (fun pa i => ⟨0, fun r _ => ?_⟩)
    change (0 : Q) ≤ Q.abs (pa.seq r) + Q.invPow2 i
    have h := Q.add_le_add (Q.abs_nonneg (pa.seq r)) (Q.invPow2_pos i).1
    rwa [Q.add_zero] at h
  have h1 : abs (expQ (p.seq n) * (expQ (q.seq n) - eq)) ≤ ofQ (Q.invPow2 (k + 1)) := by
    rw [habs_mul]
    calc abs (expQ (p.seq n)) * abs (expQ (q.seq n) - eq)
        ≤ ofQ (Q.ofNat (2 ^ M)) * abs (expQ (q.seq n) - eq) := mul_le_mul_of_nonneg_right hp_bd (habs_nn _)
      _ ≤ ofQ (Q.ofNat (2 ^ M)) * ofQ (Q.invPow2 (k + 1 + M)) :=
          mul_le_mul_of_nonneg_left (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) (ofQ_le_ofQ (Q.ofNat_nonneg _))
      _ = ofQ (Q.invPow2 (k + 1)) := by rw [← ofQ_mul, RPre.pow2_mul_invPow2 M (k + 1)]
  have h2 : abs ((expQ (p.seq n) - ep) * eq) ≤ ofQ (Q.invPow2 (k + 1)) := by
    rw [habs_mul]
    calc abs (expQ (p.seq n) - ep) * abs eq
        ≤ abs (expQ (p.seq n) - ep) * ofQ (Q.ofNat (2 ^ M)) := mul_le_mul_of_nonneg_left hq_bd (habs_nn _)
      _ = ofQ (Q.ofNat (2 ^ M)) * abs (expQ (p.seq n) - ep) := mul_comm _ _
      _ ≤ ofQ (Q.ofNat (2 ^ M)) * ofQ (Q.invPow2 (k + 1 + M)) :=
          mul_le_mul_of_nonneg_left (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) (ofQ_le_ofQ (Q.ofNat_nonneg _))
      _ = ofQ (Q.invPow2 (k + 1)) := by rw [← ofQ_mul, RPre.pow2_mul_invPow2 M (k + 1)]
  calc abs (expQ (p.seq n) * (expQ (q.seq n) - eq) + (expQ (p.seq n) - ep) * eq)
      ≤ abs (expQ (p.seq n) * (expQ (q.seq n) - eq)) + abs ((expQ (p.seq n) - ep) * eq) := habs_add _ _
    _ ≤ ofQ (Q.invPow2 (k + 1)) + ofQ (Q.invPow2 (k + 1)) := add_le_add h1 h2
    _ = ofQ (Q.invPow2 k) := by rw [← ofQ_add, Q.invPow2_succ_add]

theorem one_add_le_exp (x : R) : 1 + x ≤ exp x := by
  refine Quotient.inductionOn x (fun p => ?_)
  have hgap : ∀ k : Nat, 1 + mk p ≤ exp (mk p) + ofQ (Q.invPow2 k) := by
    intro k
    obtain ⟨N1, hN1⟩ := limR_spec (fun n => expQ (p.seq n)) (expQ_seq_cauchy p) (k + 1)
    obtain ⟨N2, hN2⟩ := p.cauchy (k + 1)
    let n := Nat.max N1 N2
    have h1 : expQ (p.seq n) ≤ exp (mk p) + ofQ (Q.invPow2 (k + 1)) := by
      have ha : expQ (p.seq n) - exp (mk p) ≤ ofQ (Q.invPow2 (k + 1)) :=
        (abs_R_le_iff.mp (hN1 n (Nat.le_max_left _ _))).2
      have hb := add_le_add_right ha (exp (mk p))
      rw [sub_eq_add_neg, add_assoc, add_comm (-exp (mk p)), add_neg, add_zero, add_comm (ofQ _)] at hb
      exact hb
    have h2 : mk p ≤ ofQ (p.seq n) + ofQ (Q.invPow2 (k + 1)) := by
      intro j; refine ⟨N2, fun m hm => ?_⟩
      change p.seq m ≤ (p.seq n + Q.invPow2 (k + 1)) + Q.invPow2 j
      have hd := (Q.abs_le_iff.mp (hN2 m n hm (Nat.le_max_right _ _))).2
      have ha := Q.add_le_add_right hd (p.seq n)
      have hl : (p.seq m - p.seq n) + p.seq n = p.seq m := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-p.seq n), Q.add_neg, Q.add_zero]
      rw [hl, Q.add_comm (Q.invPow2 (k + 1))] at ha
      have hb := Q.add_le_add ha (Q.invPow2_pos j).1
      rwa [Q.add_zero] at hb
    calc 1 + mk p
        ≤ 1 + (ofQ (p.seq n) + ofQ (Q.invPow2 (k + 1))) := add_le_add (le_refl 1) h2
      _ = (1 + ofQ (p.seq n)) + ofQ (Q.invPow2 (k + 1)) := (add_assoc _ _ _).symm
      _ ≤ expQ (p.seq n) + ofQ (Q.invPow2 (k + 1)) := add_le_add_right (expQ_ge_one_add (p.seq n)) _
      _ ≤ (exp (mk p) + ofQ (Q.invPow2 (k + 1))) + ofQ (Q.invPow2 (k + 1)) := add_le_add_right h1 _
      _ = exp (mk p) + ofQ (Q.invPow2 k) := by rw [add_assoc, ← ofQ_add, Q.invPow2_succ_add]
  apply Classical.byContradiction; intro hnot
  have hlt : exp (mk p) < 1 + mk p := lt_iff_not_le.mpr hnot
  obtain ⟨pe, hpe⟩ := Quotient.exists_rep (exp (mk p))
  obtain ⟨p1, hp1⟩ := Quotient.exists_rep (1 + mk p)
  have hpe' : mk pe = exp (mk p) := hpe
  have hp1' : mk p1 = 1 + mk p := hp1
  have hlt' : mk pe < mk p1 := by rw [hpe', hp1']; exact hlt
  obtain ⟨k, N, hN⟩ := lt_iff_witness.mp hlt'
  have hg := hgap (k + 2)
  rw [← hpe', ← hp1'] at hg
  obtain ⟨N2, hN2⟩ := hg (k + 2)
  let m := Nat.max N N2
  have hm1 := hN m (Nat.le_max_left _ _)
  have hm2 := hN2 m (Nat.le_max_right _ _)
  change p1.seq m ≤ (pe.seq m + Q.invPow2 (k + 2)) + Q.invPow2 (k + 2) at hm2
  rw [Q.add_assoc, Q.invPow2_succ_add] at hm2
  have h3 := Q.add_le_add_right (Q.le_trans hm1 hm2) (-pe.seq m)
  have hl : pe.seq m + Q.invPow2 k + -pe.seq m = Q.invPow2 k := by
    rw [Q.add_comm (pe.seq m), Q.add_assoc, Q.add_neg, Q.add_zero]
  have hr : pe.seq m + Q.invPow2 (k + 1) + -pe.seq m = Q.invPow2 (k + 1) := by
    rw [Q.add_comm (pe.seq m), Q.add_assoc, Q.add_neg, Q.add_zero]
  rw [hl, hr] at h3
  have h4 : Q.invPow2 (k + 1) < Q.invPow2 k := by
    rw [← Q.invPow2_succ_add k]
    constructor
    · have h := Q.add_le_add (Q.le_refl (Q.invPow2 (k + 1))) (Q.invPow2_pos (k + 1)).1
      rwa [Q.add_zero] at h
    · intro heq
      have hsub := congrArg (· + -Q.invPow2 (k + 1)) heq
      rw [Q.add_assoc, Q.add_neg, Q.add_zero] at hsub
      exact (Q.invPow2_pos (k + 1)).2 hsub
  exact (Q.lt_iff_not_le.mp h4) h3

theorem exp_pos (x : R) : 0 < exp x := by
  cases le_total 0 x with
  | inl hx =>
    have h1 : (1 : R) ≤ 1 + x := by have := add_le_add (le_refl (1 : R)) hx; rwa [add_zero] at this
    exact lt_of_lt_of_le zero_lt_one (le_trans h1 (one_add_le_exp x))
  | inr hx =>
    have hnx : 0 ≤ -x := by have := add_le_add_right hx (-x); rwa [add_neg, zero_add] at this
    have hpos_neg : 0 < exp (-x) := by
      have h1 : (1 : R) ≤ 1 + (-x) := by have := add_le_add (le_refl (1 : R)) hnx; rwa [add_zero] at this
      exact lt_of_lt_of_le zero_lt_one (le_trans h1 (one_add_le_exp (-x)))
    have hprod : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg, exp_zero]
    rw [lt_iff_not_le]; intro hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos_neg.1
    rw [hprod, zero_mul] at hmul
    exact (lt_iff_not_le.mp zero_lt_one) hmul

theorem exp_mono {x y : R} (h : x ≤ y) : exp x ≤ exp y := by
  have hd : 0 ≤ y - x := sub_nonneg_iff.mpr h
  have hge1 : (1 : R) ≤ exp (y - x) := by
    have h1 : (1 : R) ≤ 1 + (y - x) := by have := add_le_add (le_refl (1 : R)) hd; rwa [add_zero] at this
    exact le_trans h1 (one_add_le_exp (y - x))
  have heq : exp y = exp x * exp (y - x) := by
    rw [← exp_add]
    have hs : x + (y - x) = y := by
      rw [sub_eq_add_neg, add_comm x, add_assoc, add_comm (-x), add_neg, add_zero]
    rw [hs]
  rw [heq]
  calc exp x = exp x * 1 := (mul_one _).symm
    _ ≤ exp x * exp (y - x) := mul_le_mul_of_nonneg_left hge1 (exp_pos x).1

theorem exp_strict_mono {x y : R} (h : x < y) : exp x < exp y := by
  have hd : 0 < y - x := by
    refine ⟨sub_nonneg_iff.mpr h.1, fun hz => h.2 ?_⟩
    have hadd := congrArg (· + x) hz.symm
    rw [sub_eq_add_neg, add_assoc, add_comm (-x), add_neg, add_zero, zero_add] at hadd
    exact hadd.symm
  have hgt1 : (1 : R) < exp (y - x) := by
    have h1 : (1 : R) < 1 + (y - x) := by
      have := add_lt_add_right hd 1; rwa [zero_add, add_comm] at this
    exact lt_of_lt_of_le h1 (one_add_le_exp (y - x))
  have heq : exp y = exp x * exp (y - x) := by
    rw [← exp_add]
    have hs : x + (y - x) = y := by
      rw [sub_eq_add_neg, add_comm x, add_assoc, add_comm (-x), add_neg, add_zero]
    rw [hs]
  rw [heq]
  have hdiff : 0 < exp x * (exp (y - x) - 1) := mul_pos (exp_pos x) (by
    refine ⟨sub_nonneg_iff.mpr hgt1.1, fun hz => hgt1.2 ?_⟩
    have hadd := congrArg (· + 1) hz.symm
    rw [sub_eq_add_neg, add_assoc, add_comm (-1 : R), add_neg, add_zero, zero_add] at hadd
    exact hadd.symm)
  have hadd := add_lt_add_right hdiff (exp x)
  rw [zero_add, sub_eq_add_neg, left_distrib, mul_neg, mul_one, add_assoc,
      add_comm (-exp x), add_neg, add_zero] at hadd
  exact hadd

theorem exp_inj {x y : R} (h : exp x = exp y) : x = y := by
  cases le_total x y with
  | inl hxy =>
    apply Classical.byContradiction; intro hne
    exact (exp_strict_mono ⟨hxy, hne⟩).2 h
  | inr hyx =>
    apply Classical.byContradiction; intro hne
    exact (exp_strict_mono ⟨hyx, fun he => hne he.symm⟩).2 h.symm

theorem exists_ln (y : R) (hy : 0 < y) : ∃ x : R, exp x = y := by
  obtain ⟨B1, hB1⟩ := exists_pow2_gt y
  obtain ⟨B2, hB2⟩ := exists_pow2_gt (invPos y hy)
  let bQ : Q := Q.ofNat (2 ^ B1)
  let aQ : Q := -Q.ofNat (2 ^ B2)
  have hab : aQ ≤ bQ := by
    have h1 : aQ ≤ 0 := by
      have := Q.add_le_add_right (Q.ofNat_nonneg (2 ^ B2)) (-Q.ofNat (2 ^ B2))
      rwa [Q.zero_add, Q.add_neg] at this
    exact Q.le_trans h1 (Q.ofNat_nonneg _)
  have hhi : y ≤ exp (ofQ bQ) := by
    have h1 : ofQ bQ ≤ 1 + ofQ bQ := by
      have := add_le_add (le_refl (ofQ bQ)) zero_lt_one.1; rw [add_zero, add_comm] at this; exact this
    exact le_trans hB1 (le_trans h1 (one_add_le_exp (ofQ bQ)))
  have hlo : exp (ofQ aQ) ≤ y := by
    have hinv_le : invPos y hy ≤ exp (ofQ (Q.ofNat (2 ^ B2))) := by
      have h1 : ofQ (Q.ofNat (2 ^ B2)) ≤ 1 + ofQ (Q.ofNat (2 ^ B2)) := by
        have := add_le_add (le_refl (ofQ (Q.ofNat (2 ^ B2)))) zero_lt_one.1
        rw [add_zero, add_comm] at this; exact this
      exact le_trans hB2 (le_trans h1 (one_add_le_exp _))
    have hprod : exp (ofQ aQ) * exp (ofQ (Q.ofNat (2 ^ B2))) = 1 := by
      rw [← exp_add, ← ofQ_add, Q.add_comm, Q.add_neg, exp_ofQ, expQ_zero]
    have hmul := mul_le_mul_of_nonneg_left hinv_le (exp_pos (ofQ aQ)).1
    rw [hprod] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul hy.1
    rw [one_mul, mul_assoc, mul_comm (invPos y hy) y, mul_invPos, mul_one] at hmul2
    exact hmul2
  obtain ⟨Be, hBe⟩ := exists_pow2_gt (expQ bQ)
  have hcont : ∀ k : Nat, ∃ d : Nat, ∀ u v : Q, aQ ≤ u → u ≤ v → v ≤ bQ →
      v - u ≤ Q.invPow2 d → exp (ofQ v) - exp (ofQ u) ≤ ofQ (Q.invPow2 k) := by
    intro k
    refine ⟨k + 1 + Be, fun u v _ huv hvb hdiff => ?_⟩
    rw [exp_ofQ, exp_ofQ]
    have hdiff1 : v - u ≤ 1 := by
      have h1 : Q.invPow2 (k + 1 + Be) ≤ Q.invPow2 0 := Q.invPow2_mono (Nat.zero_le _)
      have h0 : Q.invPow2 0 = 1 := Quotient.sound (by show QPre.equiv _ _; unfold QPre.equiv QPre.ofNat; rfl)
      rw [h0] at h1; exact Q.le_trans hdiff h1
    have h2mul : Q.ofNat 2 * Q.invPow2 (k + 1 + Be) = Q.invPow2 (k + Be) := by
      have h2 : Q.ofNat 2 = Q.ofNat (2 ^ 1) := rfl
      have heq : k + 1 + Be = (k + Be) + 1 := by omega
      rw [h2, heq]; exact RPre.pow2_mul_invPow2 1 (k + Be)
    calc expQ v - expQ u
        ≤ expQ bQ * ofQ (Q.ofNat 2 * (v - u)) := expQ_sub_le huv hvb hdiff1
      _ ≤ expQ bQ * ofQ (Q.ofNat 2 * Q.invPow2 (k + 1 + Be)) :=
          mul_le_mul_of_nonneg_left (ofQ_le_ofQ (Q.mul_le_mul_of_nonneg_left hdiff (Q.ofNat_nonneg 2)))
                                    (expQ_pos bQ).1
      _ = expQ bQ * ofQ (Q.invPow2 (k + Be)) := by rw [h2mul]
      _ ≤ ofQ (Q.ofNat (2 ^ Be)) * ofQ (Q.invPow2 (k + Be)) :=
          mul_le_mul_of_nonneg_right hBe (ofQ_le_ofQ (Q.invPow2_pos _).1)
      _ = ofQ (Q.invPow2 k) := by rw [← ofQ_mul, RPre.pow2_mul_invPow2 Be k]
  obtain ⟨x, _, _, hfx⟩ := bisection exp y aQ bQ hab (fun _ _ h => exp_mono h) hcont hlo hhi
  exact ⟨x, hfx⟩

noncomputable def ln (y : R) (hy : 0 < y) : R :=
  Classical.choose (exists_ln y hy)

theorem exp_ln (y : R) (hy : 0 < y) : exp (ln y hy) = y :=
  Classical.choose_spec (exists_ln y hy)

theorem ln_exp (x : R) : ln (exp x) (exp_pos x) = x :=
  exp_inj (exp_ln (exp x) (exp_pos x))

theorem ln_one : ln 1 zero_lt_one = 0 := by
  apply exp_inj; rw [exp_ln, exp_zero]

theorem ln_mul {a b : R} (ha : 0 < a) (hb : 0 < b) :
    ln (a * b) (mul_pos ha hb) = ln a ha + ln b hb := by
  apply exp_inj; rw [exp_ln, exp_add, exp_ln, exp_ln]

theorem ln_invPos {a : R} (ha : 0 < a) :
    ln (invPos a ha) (invPos_pos a ha) = -ln a ha := by
  have h1 : ln a ha + ln (invPos a ha) (invPos_pos a ha) = 0 := by
    rw [← ln_mul ha (invPos_pos a ha)]
    have heq : a * invPos a ha = 1 := mul_invPos a ha
    have hln : ln (a * invPos a ha) (mul_pos ha (invPos_pos a ha)) = ln 1 zero_lt_one := by
      apply exp_inj; rw [exp_ln, exp_ln, heq]
    rw [hln, ln_one]
  have h2 := congrArg (· + -ln a ha) h1
  rw [add_comm (ln a ha), add_assoc, add_neg, add_zero, zero_add] at h2
  exact h2

theorem ln_divPos {a b : R} (ha : 0 < a) (hb : 0 < b) :
    ln (divPos a b hb) (mul_pos ha (invPos_pos b hb)) = ln a ha - ln b hb := by
  unfold divPos
  rw [ln_mul ha (invPos_pos b hb), ln_invPos hb, sub_eq_add_neg]

theorem ln_le_sub_one {y : R} (hy : 0 < y) : ln y hy ≤ y - 1 := by
  have h := one_add_le_exp (ln y hy)
  rw [exp_ln] at h
  have h1 := add_le_add_right h (-1)
  rw [add_comm (1 : R), add_assoc, add_neg, add_zero] at h1
  exact h1

theorem ln_mono {a b : R} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    ln a ha ≤ ln b hb := by
  cases le_total (ln a ha) (ln b hb) with
  | inl h => exact h
  | inr hba =>
    by_cases heq : ln a ha = ln b hb
    · rw [heq]; exact le_refl _
    · have hlt : exp (ln b hb) < exp (ln a ha) := exp_strict_mono ⟨hba, fun h => heq h.symm⟩
      rw [exp_ln, exp_ln] at hlt
      exact absurd hab (lt_iff_not_le.mp hlt)

theorem ln_proof_irrel {a b : R} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    ln a ha = ln b hb := by
  apply exp_inj; rw [exp_ln, exp_ln, h]

theorem ln_nonneg_of_one_le {a : R} (ha : 0 < a) (h1 : 1 ≤ a) : 0 ≤ ln a ha := by
  rw [← ln_one]; exact ln_mono zero_lt_one ha h1

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  show ofQ (Q.ofNat (m + n)) = ofQ (Q.ofNat m) + ofQ (Q.ofNat n)
  rw [← ofQ_add]; congr 1
  apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.add QPre.ofNat; dsimp; omega

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  have hq : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n := by
    apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat
    change ((m * n : Nat) : Int) * 1 = ((m : Int) * (n : Int)) * 1
    rw [Int.natCast_mul]
  show ofQ (Q.ofNat (m * n)) = ofQ (Q.ofNat m * Q.ofNat n)
  rw [hq]

theorem eq_zero_of_not_pos {x : R} (hx0 : 0 ≤ x) (hnot : ¬ 0 < x) : x = 0 := by
  by_cases hz : x = 0
  · exact hz
  · exact absurd ⟨hx0, fun h => hz h.symm⟩ hnot

theorem divPos_proof_irrel {a b1 b2 : R} (hb1 : 0 < b1) (hb2 : 0 < b2) (h : b1 = b2) :
    divPos a b1 hb1 = divPos a b2 hb2 := by
  subst h; rfl

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofQ_le_ofQ (Q.ofNat_le_ofNat h)

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n := ofNat_le_ofNat (Nat.zero_le n)

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n :=
  ofQ_lt_ofQ ⟨Q.ofNat_nonneg n, fun h => by
    have heq : QPre.equiv (QPre.ofNat 0) (QPre.ofNat n) := Quotient.exact h
    unfold QPre.equiv QPre.ofNat at heq; dsimp at heq; omega⟩

theorem abs_nonneg (a : R) : 0 ≤ abs a := by
  refine Quotient.inductionOn a (fun p k => ⟨0, fun n _ => ?_⟩)
  change (0 : Q) ≤ Q.abs (p.seq n) + Q.invPow2 k
  have h := Q.add_le_add (Q.abs_nonneg (p.seq n)) (Q.invPow2_pos k).1
  rwa [Q.add_zero] at h

theorem abs_add (a b : R) : abs (a + b) ≤ abs a + abs b := by
  refine Quotient.inductionOn₂ a b (fun p q k => ⟨0, fun n _ => ?_⟩)
  change Q.abs (p.seq n + q.seq n) ≤ (Q.abs (p.seq n) + Q.abs (q.seq n)) + Q.invPow2 k
  have h := Q.add_le_add (Q.abs_add (p.seq n) (q.seq n)) (Q.invPow2_pos k).1
  rwa [Q.add_zero] at h

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b :=
  Quotient.inductionOn₂ a b (fun p q => eq_of_pointwise (fun n => Q.abs_mul (p.seq n) (q.seq n)))

theorem le_abs (a : R) : a ≤ abs a := (abs_R_le_iff.mp (le_refl (abs a))).2

theorem neg_le_abs (a : R) : -a ≤ abs a := by
  have h := (abs_R_le_iff.mp (le_refl (abs a))).1
  have h2 := neg_le_neg h; rwa [neg_neg] at h2

theorem abs_eq_self {a : R} (ha : 0 ≤ a) : abs a = a := abs_R_eq_self ha

theorem abs_neg (a : R) : abs (-a) = abs a :=
  Quotient.inductionOn a (fun p => eq_of_pointwise (fun n => Q.abs_neg (p.seq n)))

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  cases le_total 0 a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hna : 0 ≤ -a := by have := add_le_add_right h (-a); rwa [add_neg, zero_add] at this
    have h1 := mul_nonneg hna hna
    rwa [neg_mul, mul_neg, neg_neg] at h1

theorem divPos_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ divPos a b hb :=
  mul_nonneg ha (invPos_pos b hb).1

theorem divPos_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < divPos a b hb :=
  mul_pos ha (invPos_pos b hb)

theorem divPos_le_divPos_of_le {a b c : R} (hab : a ≤ b) (hc : 0 < c) :
    divPos a c hc ≤ divPos b c hc :=
  mul_le_mul_of_nonneg_right hab (invPos_pos c hc).1

theorem invPos_le_invPos {a b : R} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    invPos b hb ≤ invPos a ha := by
  have h1 : a * invPos b hb ≤ b * invPos b hb :=
    mul_le_mul_of_nonneg_right hab (invPos_pos b hb).1
  rw [mul_invPos] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (invPos_pos a ha).1
  rw [← mul_assoc, mul_comm (invPos a ha) a, mul_invPos, one_mul, mul_one] at h2
  exact h2

theorem divPos_self (a : R) (ha : 0 < a) : divPos a a ha = 1 := mul_invPos a ha

theorem divPos_mul_divPos {a b c d : R} (hb : 0 < b) (hd : 0 < d) :
    divPos a b hb * divPos c d hd = divPos (a * c) (b * d) (mul_pos hb hd) := by
  unfold divPos
  have hinv : invPos b hb * invPos d hd = invPos (b * d) (mul_pos hb hd) := by
    have h1 : (b * d) * (invPos b hb * invPos d hd) = 1 := by
      calc (b * d) * (invPos b hb * invPos d hd)
          = (b * invPos b hb) * (d * invPos d hd) := by
            rw [mul_assoc b d, ← mul_assoc d (invPos b hb), mul_comm d (invPos b hb),
                mul_assoc (invPos b hb) d, ← mul_assoc b (invPos b hb)]
        _ = 1 * 1 := by rw [mul_invPos, mul_invPos]
        _ = 1 := mul_one 1
    have h2 := congrArg (· * invPos (b * d) (mul_pos hb hd)) h1
    rw [one_mul, mul_comm (b * d), mul_assoc, mul_invPos, mul_one] at h2
    exact h2
  calc (a * invPos b hb) * (c * invPos d hd)
      = (a * c) * (invPos b hb * invPos d hd) := by
        rw [mul_assoc a (invPos b hb), ← mul_assoc (invPos b hb) c,
            mul_comm (invPos b hb) c, mul_assoc c (invPos b hb), ← mul_assoc a c]
    _ = (a * c) * invPos (b * d) (mul_pos hb hd) := by rw [hinv]

theorem divPos_mul_divPos_comm_eq_one {a b : R} (ha : 0 < a) (hb : 0 < b) :
    divPos a b hb * divPos b a ha = 1 := by
  rw [divPos_mul_divPos, divPos_proof_irrel (mul_pos hb ha) (mul_pos ha hb) (mul_comm b a), divPos_self]

end R

/-! ## Section 3: Finite Sums, Stochastic Processes, Semimeasures, and Reactive Environments -/

def rSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => rSum f n + f n

theorem rSum_zero (f : Nat → R) : rSum f 0 = 0 := rfl
theorem rSum_succ (f : Nat → R) (n : Nat) : rSum f (n + 1) = rSum f n + f n := rfl

theorem rSum_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i = g i) : rSum f n = rSum g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [rSum_succ, rSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem rSum_nonneg {f : Nat → R} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ rSum f n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ m ih =>
    rw [rSum_succ]
    have h1 := R.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))
    rwa [R.add_zero] at h1

theorem rSum_mono {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) : rSum f n ≤ rSum g n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ m ih =>
    rw [rSum_succ, rSum_succ]
    exact R.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem rSum_add (f g : Nat → R) (n : Nat) : rSum (fun i => f i + g i) n = rSum f n + rSum g n := by
  induction n with
  | zero => rw [rSum_zero, rSum_zero, rSum_zero, R.add_zero]
  | succ m ih =>
    rw [rSum_succ, rSum_succ, rSum_succ, ih]
    rw [R.add_assoc (rSum f m), ← R.add_assoc (rSum g m), R.add_comm (rSum g m) (f m),
        R.add_assoc (f m), ← R.add_assoc]

theorem rSum_sub (f g : Nat → R) (n : Nat) : rSum (fun i => f i - g i) n = rSum f n - rSum g n := by
  induction n with
  | zero =>
    rw [rSum_zero, rSum_zero, rSum_zero, R.sub_self]
  | succ m ih =>
    rw [rSum_succ, rSum_succ, rSum_succ, ih, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.neg_add, R.add_assoc (rSum f m), ← R.add_assoc (-rSum g m),
        R.add_comm (-rSum g m) (f m), R.add_assoc (f m), ← R.add_assoc]

theorem rSum_mul_left (c : R) (f : Nat → R) (n : Nat) : rSum (fun i => c * f i) n = c * rSum f n := by
  induction n with
  | zero => rw [rSum_zero, rSum_zero, R.mul_zero]
  | succ m ih => rw [rSum_succ, rSum_succ, ih, R.left_distrib]

theorem rSum_mul_right (f : Nat → R) (c : R) (n : Nat) : rSum (fun i => f i * c) n = rSum f n * c := by
  induction n with
  | zero => rw [rSum_zero, rSum_zero, R.zero_mul]
  | succ m ih => rw [rSum_succ, rSum_succ, ih, R.right_distrib]

theorem rSum_const (c : R) (n : Nat) : rSum (fun _ => c) n = R.ofNat n * c := by
  induction n with
  | zero => rw [rSum_zero]; change 0 = (0 : R) * c; rw [R.zero_mul]
  | succ m ih =>
    rw [rSum_succ, ih, R.ofNat_add, R.right_distrib]
    change R.ofNat m * c + c = R.ofNat m * c + 1 * c
    rw [R.one_mul]

theorem rSum_split (f : Nat → R) (m d : Nat) :
    rSum f (m + d) = rSum f m + rSum (fun i => f (m + i)) d := by
  induction d with
  | zero => rw [Nat.add_zero, rSum_zero, R.add_zero]
  | succ k ih =>
    have heq : m + (k + 1) = (m + k) + 1 := by omega
    rw [heq, rSum_succ, rSum_succ, ih, R.add_assoc]

theorem rSum_swap (f : Nat → Nat → R) (m n : Nat) :
    rSum (fun i => rSum (fun j => f i j) n) m = rSum (fun j => rSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    rw [rSum_zero]
    symm
    have h0 : rSum (fun _ => (0 : R)) n = 0 := by rw [rSum_const, R.mul_zero]
    exact h0
  | succ k ih =>
    rw [rSum_succ, ih]
    rw [← rSum_add]
    exact rSum_congr (fun j _ => rfl)

theorem rSum_abs_le (f : Nat → R) (n : Nat) : R.abs (rSum f n) ≤ rSum (fun i => R.abs (f i)) n := by
  induction n with
  | zero => rw [rSum_zero, rSum_zero, R.abs_eq_self (R.le_refl 0)]; exact R.le_refl 0
  | succ m ih => rw [rSum_succ, rSum_succ]; exact R.le_trans (R.abs_add _ _) (R.add_le_add ih (R.le_refl _))

/-- Finite-sum Cauchy–Schwarz inequality on `R`: `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`. -/
theorem cauchy_schwarz_rSum (a b : Nat → R) (n : Nat) :
    rSum (fun i => a i * b i) n * rSum (fun i => a i * b i) n ≤
    rSum (fun i => a i * a i) n * rSum (fun i => b i * b i) n := by
  -- Lagrange identity: (∑ a^2)(∑ b^2) - (∑ ab)^2 = (1/2) ∑_i ∑_j (a_i b_j - a_j b_i)^2 ≥ 0
  have hlagrange :
      R.ofNat 2 * (rSum (fun i => a i * a i) n * rSum (fun i => b i * b i) n -
                   rSum (fun i => a i * b i) n * rSum (fun i => a i * b i) n) =
      rSum (fun i => rSum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)) n) n := by
    have hexpand : ∀ i j,
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
        R.ofNat 2 * ((a i * b i) * (a j * b j)) := by
      intro i j
      have h2 : R.ofNat 2 = (1 : R) + 1 := by
        change R.ofNat (1 + 1) = 1 + 1; exact R.ofNat_add 1 1
      have hxy : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
        calc (a i * b j) * (a j * b i)
            = a i * (b j * (a j * b i)) := R.mul_assoc _ _ _
          _ = a i * ((a j * b i) * b j) := by rw [R.mul_comm (b j)]
          _ = a i * (a j * (b i * b j)) := by rw [R.mul_assoc (a j)]
          _ = a i * (b i * (a j * b j)) := by rw [← R.mul_assoc (a j) (b i), R.mul_comm (a j) (b i), R.mul_assoc (b i)]
          _ = (a i * b i) * (a j * b j) := (R.mul_assoc _ _ _).symm
      have h1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
        rw [R.mul_assoc (a i) (b j), ← R.mul_assoc (b j) (a i), R.mul_comm (b j) (a i),
            R.mul_assoc (a i) (b j), ← R.mul_assoc (a i) (a i)]
      have h3 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by
        rw [R.mul_assoc (a j) (b i), ← R.mul_assoc (b i) (a j), R.mul_comm (b i) (a j),
            R.mul_assoc (a j) (b i), ← R.mul_assoc (a j) (a j)]
      let X := a i * b j
      let Y := a j * b i
      have hsq : (X - Y) * (X - Y) = (X * X + Y * Y) - ((1 : R) + 1) * (X * Y) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.right_distrib, R.left_distrib, R.left_distrib,
            R.mul_neg, R.neg_mul, R.neg_mul, R.mul_neg, R.neg_neg, R.mul_comm Y X,
            R.right_distrib (1 : R) 1 (X * Y), R.one_mul, R.neg_add]
        rw [R.add_assoc (X * X), ← R.add_assoc (-(X * Y)),
            R.add_comm (-(X * Y) + -(X * Y)) (Y * Y), ← R.add_assoc (X * X)]
      rw [h2, hsq, h1, h3, hxy]
    have hrhs :
        rSum (fun i => rSum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)) n) n =
        (rSum (fun i => a i * a i) n * rSum (fun j => b j * b j) n +
         rSum (fun j => a j * a j) n * rSum (fun i => b i * b i) n) -
        R.ofNat 2 * (rSum (fun i => a i * b i) n * rSum (fun j => a j * b j) n) := by
      have hcongr := rSum_congr (n := n) (fun i _ => rSum_congr (n := n) (fun j _ => hexpand i j))
      rw [hcongr]
      have hsub1 : ∀ i,
          rSum (fun j => ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
                         R.ofNat 2 * ((a i * b i) * (a j * b j))) n =
          ((a i * a i) * rSum (fun j => b j * b j) n + rSum (fun j => a j * a j) n * (b i * b i)) -
          R.ofNat 2 * ((a i * b i) * rSum (fun j => a j * b j) n) := by
        intro i
        rw [rSum_sub, rSum_add, rSum_mul_left, rSum_mul_right, rSum_mul_left, rSum_mul_left]
      rw [rSum_congr (fun i _ => hsub1 i), rSum_sub, rSum_add, rSum_mul_right, rSum_mul_left,
          rSum_mul_left, rSum_mul_right]
    rw [hrhs]
    have h2 : R.ofNat 2 = (1 : R) + 1 := by change R.ofNat (1 + 1) = 1 + 1; exact R.ofNat_add 1 1
    rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
    conv => lhs; arg 1; rw [h2, R.right_distrib, R.one_mul]
    rfl
  have hnn : 0 ≤ rSum (fun i => rSum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)) n) n :=
    rSum_nonneg (fun i _ => rSum_nonneg (fun j _ => R.sq_nonneg _))
  rw [← hlagrange] at hnn
  have h2pos : (0 : R) < R.ofNat 2 := R.ofNat_pos (by omega)
  have hmul := R.mul_le_mul_of_nonneg_left hnn (R.invPos_pos _ h2pos).1
  rw [R.mul_zero, ← R.mul_assoc, R.mul_comm (R.invPos _ h2pos), R.mul_invPos, R.one_mul] at hmul
  exact R.sub_nonneg_iff.mp hmul

/-- Sum over `Fin A`. -/
def finSum {A : Nat} (f : Fin A → R) : R :=
  rSum (fun i => if h : i < A then f ⟨i, h⟩ else 0) A

theorem finSum_congr {A : Nat} {f g : Fin A → R} (h : ∀ a : Fin A, f a = g a) :
    finSum f = finSum g :=
  rSum_congr (fun i hi => by rw [dite_eq_left hi, dite_eq_left hi, h ⟨i, hi⟩])

theorem finSum_nonneg {A : Nat} {f : Fin A → R} (h : ∀ a : Fin A, 0 ≤ f a) : 0 ≤ finSum f :=
  rSum_nonneg (fun i hi => by rw [dite_eq_left hi]; exact h ⟨i, hi⟩)

theorem finSum_mono {A : Nat} {f g : Fin A → R} (h : ∀ a : Fin A, f a ≤ g a) :
    finSum f ≤ finSum g :=
  rSum_mono (fun i hi => by rw [dite_eq_left hi, dite_eq_left hi]; exact h ⟨i, hi⟩)

theorem finSum_add {A : Nat} (f g : Fin A → R) :
    finSum (fun a => f a + g a) = finSum f + finSum g := by
  unfold finSum
  rw [← rSum_add]
  exact rSum_congr (fun i hi => by rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi])

theorem finSum_sub {A : Nat} (f g : Fin A → R) :
    finSum (fun a => f a - g a) = finSum f - finSum g := by
  unfold finSum
  rw [← rSum_sub]
  exact rSum_congr (fun i hi => by rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi])

theorem finSum_mul_left {A : Nat} (c : R) (f : Fin A → R) :
    finSum (fun a => c * f a) = c * finSum f := by
  unfold finSum
  rw [← rSum_mul_left]
  exact rSum_congr (fun i hi => by rw [dite_eq_left hi, dite_eq_left hi])

theorem finSum_mul_right {A : Nat} (f : Fin A → R) (c : R) :
    finSum (fun a => f a * c) = finSum f * c := by
  unfold finSum
  rw [← rSum_mul_right]
  exact rSum_congr (fun i hi => by rw [dite_eq_left hi, dite_eq_left hi])

theorem finSum_abs_le {A : Nat} (f : Fin A → R) :
    R.abs (finSum f) ≤ finSum (fun a => R.abs (f a)) := by
  unfold finSum
  refine R.le_trans (rSum_abs_le _ A) ?_
  exact rSum_mono (fun i hi => by rw [dite_eq_left hi, dite_eq_left hi]; exact R.le_refl _)

theorem cauchy_schwarz_finSum {A : Nat} (a b : Fin A → R) :
    finSum (fun x => a x * b x) * finSum (fun x => a x * b x) ≤
    finSum (fun x => a x * a x) * finSum (fun x => b x * b x) := by
  let fa : Nat → R := fun i => if h : i < A then a ⟨i, h⟩ else 0
  let fb : Nat → R := fun i => if h : i < A then b ⟨i, h⟩ else 0
  have h1 : finSum (fun x => a x * b x) = rSum (fun i => fa i * fb i) A :=
    rSum_congr (fun i hi => by dsimp only [fa, fb]; rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi])
  have h2 : finSum (fun x => a x * a x) = rSum (fun i => fa i * fa i) A :=
    rSum_congr (fun i hi => by dsimp only [fa]; rw [dite_eq_left hi, dite_eq_left hi])
  have h3 : finSum (fun x => b x * b x) = rSum (fun i => fb i * fb i) A :=
    rSum_congr (fun i hi => by dsimp only [fb]; rw [dite_eq_left hi, dite_eq_left hi])
  rw [h1, h2, h3]
  exact cauchy_schwarz_rSum fa fb A

/-- Sum over all strings of length `k` in a finite alphabet `Fin A`. -/
def strSum (A : Nat) : Nat → (List (Fin A) → R) → R
  | 0, f => f []
  | k + 1, f => strSum A k (fun x => finSum (fun a : Fin A => f (x ++ [a])))

theorem strSum_congr {A k : Nat} {f g : List (Fin A) → R}
    (h : ∀ x : List (Fin A), x.length = k → f x = g x) :
    strSum A k f = strSum A k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    unfold strSum
    exact ih (fun x hx => finSum_congr (fun a => h (x ++ [a]) (by simp [hx])))

theorem strSum_nonneg {A k : Nat} {f : List (Fin A) → R}
    (h : ∀ x : List (Fin A), x.length = k → 0 ≤ f x) :
    0 ≤ strSum A k f := by
  induction k generalizing f with
  | zero => exact h [] rfl
  | succ m ih =>
    unfold strSum
    exact ih (fun x hx => finSum_nonneg (fun a => h (x ++ [a]) (by simp [hx])))

theorem strSum_mono {A k : Nat} {f g : List (Fin A) → R}
    (h : ∀ x : List (Fin A), x.length = k → f x ≤ g x) :
    strSum A k f ≤ strSum A k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    unfold strSum
    exact ih (fun x hx => finSum_mono (fun a => h (x ++ [a]) (by simp [hx])))

theorem strSum_add {A k : Nat} (f g : List (Fin A) → R) :
    strSum A k (fun x => f x + g x) = strSum A k f + strSum A k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ m ih =>
    unfold strSum
    have h1 := strSum_congr (A := A) (k := m)
      (fun x _ => finSum_add (fun a => f (x ++ [a])) (fun a => g (x ++ [a])))
    rw [h1, ih]

theorem strSum_mul_left {A k : Nat} (c : R) (f : List (Fin A) → R) :
    strSum A k (fun x => c * f x) = c * strSum A k f := by
  induction k generalizing f with
  | zero => rfl
  | succ m ih =>
    unfold strSum
    have h1 := strSum_congr (A := A) (k := m) (fun x _ => finSum_mul_left c (fun a => f (x ++ [a])))
    rw [h1, ih]

theorem strSum_mul_right {A k : Nat} (f : List (Fin A) → R) (c : R) :
    strSum A k (fun x => f x * c) = strSum A k f * c := by
  induction k generalizing f with
  | zero => rfl
  | succ m ih =>
    unfold strSum
    have h1 := strSum_congr (A := A) (k := m) (fun x _ => finSum_mul_right (fun a => f (x ++ [a])) c)
    rw [h1, ih]

theorem strSum_split (A t h : Nat) (f : List (Fin A) → R) :
    strSum A (t + h) f = strSum A t (fun x => strSum A h (fun y => f (x ++ y))) := by
  induction h generalizing f with
  | zero =>
    rw [Nat.add_zero]
    exact strSum_congr (fun x _ => by simp [strSum])
  | succ m ih =>
    have heq : t + (m + 1) = (t + m) + 1 := by omega
    rw [heq]; change strSum A (t + m) (fun z => finSum (fun a : Fin A => f (z ++ [a]))) =
                     strSum A t (fun x => strSum A m (fun y => finSum (fun a : Fin A => f (x ++ (y ++ [a])))))
    rw [ih (fun z => finSum (fun a : Fin A => f (z ++ [a])))]
    exact strSum_congr (fun x _ => strSum_congr (fun y _ => finSum_congr (fun a => by rw [List.append_assoc])))

theorem strSum_abs_le {A k : Nat} (f : List (Fin A) → R) :
    R.abs (strSum A k f) ≤ strSum A k (fun x => R.abs (f x)) := by
  induction k generalizing f with
  | zero => exact R.le_refl _
  | succ m ih =>
    unfold strSum
    exact R.le_trans (ih _) (strSum_mono (fun x _ => finSum_abs_le _))

theorem cauchy_schwarz_strSum (A k : Nat) (a b : List (Fin A) → R) :
    strSum A k (fun x => a x * b x) * strSum A k (fun x => a x * b x) ≤
    strSum A k (fun x => a x * a x) * strSum A k (fun x => b x * b x) := by
  induction k generalizing a b with
  | zero =>
    change (a [] * b []) * (a [] * b []) ≤ (a [] * a []) * (b [] * b [])
    have heq : (a [] * b []) * (a [] * b []) = (a [] * a []) * (b [] * b []) := by
      rw [R.mul_assoc (a []) (b []), ← R.mul_assoc (b []) (a []), R.mul_comm (b []) (a []),
          R.mul_assoc (a []) (b []), ← R.mul_assoc (a []) (a [])]
    rw [heq]; exact R.le_refl _
  | succ m ih =>
    unfold strSum
    -- By Cauchy-Schwarz on Fin A for each x, then Cauchy-Schwarz on length m!
    let sa : List (Fin A) → R := fun x => R.sqrt (finSum (fun c => a (x ++ [c]) * a (x ++ [c])))
      (finSum_nonneg (fun c => R.sq_nonneg _))
    let sb : List (Fin A) → R := fun x => R.sqrt (finSum (fun c => b (x ++ [c]) * b (x ++ [c])))
      (finSum_nonneg (fun c => R.sq_nonneg _))
    have hpt : ∀ x, R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) ≤ sa x * sb x := by
      intro x
      have hsq : finSum (fun c => a (x ++ [c]) * b (x ++ [c])) * finSum (fun c => a (x ++ [c]) * b (x ++ [c])) ≤
                 (sa x * sb x) * (sa x * sb x) := by
        have hrew : (sa x * sb x) * (sa x * sb x) = (sa x * sa x) * (sb x * sb x) := by
          rw [R.mul_assoc (sa x) (sb x), ← R.mul_assoc (sb x) (sa x), R.mul_comm (sb x) (sa x),
              R.mul_assoc (sa x) (sb x), ← R.mul_assoc (sa x) (sa x)]
        rw [hrew, R.sqrt_mul_self, R.sqrt_mul_self]
        exact cauchy_schwarz_finSum (fun c => a (x ++ [c])) (fun c => b (x ++ [c]))
      have hnn_rhs : 0 ≤ sa x * sb x := R.mul_nonneg (R.sqrt_nonneg _ _) (R.sqrt_nonneg _ _)
      have habs_sq : R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) *
                     R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) ≤
                     (sa x * sb x) * (sa x * sb x) := by
        rw [← R.abs_mul, R.abs_eq_self (R.sq_nonneg _)]; exact hsq
      cases R.le_total (R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c])))) (sa x * sb x) with
      | inl h => exact h
      | inr hge =>
        by_cases heq : R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) = sa x * sb x
        · rw [heq]; exact R.le_refl _
        · have hlt : sa x * sb x < R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) :=
            ⟨hge, fun h => heq h.symm⟩
          have hpos_lhs : 0 < R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) :=
            R.lt_of_le_of_lt hnn_rhs hlt
          have hdiff : 0 < R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) - sa x * sb x := by
            refine ⟨R.sub_nonneg_iff.mpr hlt.1, fun hz => hlt.2 ?_⟩
            have hadd := congrArg (· + sa x * sb x) hz.symm
            rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(sa x * sb x)), R.add_neg, R.add_zero, R.zero_add] at hadd
            exact hadd.symm
          have hsum_pos : 0 < R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) + sa x * sb x :=
            R.add_pos_of_pos_of_nonneg hpos_lhs hnn_rhs
          have hprod_pos := R.mul_pos hdiff hsum_pos
          have hfac : (R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) - sa x * sb x) *
                      (R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) + sa x * sb x) =
                      R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) *
                      R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) -
                      (sa x * sb x) * (sa x * sb x) := by
            let U := R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c])))
            let V := sa x * sb x
            show (U - V) * (U + V) = U * U - V * V
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.right_distrib, R.left_distrib, R.left_distrib,
                R.neg_mul, R.neg_mul, R.add_assoc, ← R.add_assoc (U * V), R.mul_comm V U,
                R.add_neg, R.zero_add]
          rw [hfac] at hprod_pos
          have hle0 : R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) *
                      R.abs (finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) -
                      (sa x * sb x) * (sa x * sb x) ≤ 0 := by
            have := R.add_le_add_right habs_sq (-((sa x * sb x) * (sa x * sb x)))
            rwa [R.add_neg] at this
          exact absurd hle0 (R.lt_iff_not_le.mp hprod_pos)
    have hsum_abs : R.abs (strSum A m (fun x => finSum (fun c => a (x ++ [c]) * b (x ++ [c])))) ≤
                    strSum A m (fun x => sa x * sb x) :=
      R.le_trans (strSum_abs_le _) (strSum_mono (fun x _ => hpt x))
    have hsq1 : strSum A m (fun x => finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) *
                strSum A m (fun x => finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) ≤
                strSum A m (fun x => sa x * sb x) * strSum A m (fun x => sa x * sb x) := by
      have habs_eq : strSum A m (fun x => finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) *
                     strSum A m (fun x => finSum (fun c => a (x ++ [c]) * b (x ++ [c]))) =
                     R.abs (strSum A m (fun x => finSum (fun c => a (x ++ [c]) * b (x ++ [c])))) *
                     R.abs (strSum A m (fun x => finSum (fun c => a (x ++ [c]) * b (x ++ [c])))) := by
        rw [← R.abs_mul, R.abs_eq_self (R.sq_nonneg _)]
      rw [habs_eq]
      have hnn : 0 ≤ strSum A m (fun x => sa x * sb x) :=
        strSum_nonneg (fun x _ => R.mul_nonneg (R.sqrt_nonneg _ _) (R.sqrt_nonneg _ _))
      calc R.abs _ * R.abs _
          ≤ R.abs _ * strSum A m (fun x => sa x * sb x) := R.mul_le_mul_of_nonneg_left hsum_abs (R.abs_nonneg _)
        _ ≤ strSum A m (fun x => sa x * sb x) * strSum A m (fun x => sa x * sb x) :=
            R.mul_le_mul_of_nonneg_right hsum_abs hnn
    have hsq2 := ih sa sb
    have hsa : strSum A m (fun x => sa x * sa x) = strSum A m (fun x => finSum (fun c => a (x ++ [c]) * a (x ++ [c]))) :=
      strSum_congr (fun x _ => R.sqrt_mul_self _ _)
    have hsb : strSum A m (fun x => sb x * sb x) = strSum A m (fun x => finSum (fun c => b (x ++ [c]) * b (x ++ [c]))) :=
      strSum_congr (fun x _ => R.sqrt_mul_self _ _)
    rw [hsa, hsb] at hsq2
    exact R.le_trans hsq1 hsq2

/-! ### Concrete Probability Measures, Semimeasures, Dominance, and Reactive AIXI Environments -/

structure Measure (A : Nat) where
  prob : List (Fin A) → R
  nonneg : ∀ x, 0 ≤ prob x
  empty_one : prob [] = 1
  sum_next : ∀ x, finSum (fun a => prob (x ++ [a])) = prob x

structure Semimeasure (A : Nat) where
  prob : List (Fin A) → R
  nonneg : ∀ x, 0 ≤ prob x
  empty_le_one : prob [] ≤ 1
  sum_next_le : ∀ x, finSum (fun a => prob (x ++ [a])) ≤ prob x

def Measure.toSemimeasure {A : Nat} (μ : Measure A) : Semimeasure A where
  prob := μ.prob
  nonneg := μ.nonneg
  empty_le_one := μ.empty_one ▸ R.le_refl 1
  sum_next_le := fun x => μ.sum_next x ▸ R.le_refl (μ.prob x)

structure Dominates {A : Nat} (ξ : Semimeasure A) (μ : Measure A) (w : R) : Prop where
  w_pos : 0 < w
  w_le_one : w ≤ 1
  dom : ∀ x, w * μ.prob x ≤ ξ.prob x

theorem Measure.strSum_eq {A : Nat} (μ : Measure A) (x : List (Fin A)) (h : Nat) :
    strSum A h (fun y => μ.prob (x ++ y)) = μ.prob x := by
  induction h with
  | zero => simp [strSum]
  | succ m ih =>
    unfold strSum
    have h1 := strSum_congr (A := A) (k := m) (fun y _ => by
      have := μ.sum_next (x ++ y)
      simpa [List.append_assoc] using this)
    rw [h1, ih]

theorem Measure.strSum_one {A : Nat} (μ : Measure A) (n : Nat) :
    strSum A n μ.prob = 1 := by
  have h := μ.strSum_eq [] n
  simpa [μ.empty_one] using h

theorem Semimeasure.strSum_le {A : Nat} (ξ : Semimeasure A) (x : List (Fin A)) (h : Nat) :
    strSum A h (fun y => ξ.prob (x ++ y)) ≤ ξ.prob x := by
  induction h with
  | zero => simp [strSum]; exact R.le_refl _
  | succ m ih =>
    unfold strSum
    have h1 := strSum_mono (A := A) (k := m) (fun y _ => by
      have := ξ.sum_next_le (x ++ y)
      simpa [List.append_assoc] using this)
    exact R.le_trans h1 ih

theorem Semimeasure.strSum_le_one {A : Nat} (ξ : Semimeasure A) (n : Nat) :
    strSum A n ξ.prob ≤ 1 := by
  have h := ξ.strSum_le [] n
  exact R.le_trans (by simpa using h) ξ.empty_le_one

theorem Dominates.xi_pos_of_mu_pos {A : Nat} {ξ : Semimeasure A} {μ : Measure A} {w : R}
    (hdom : Dominates ξ μ w) {x : List (Fin A)} (hμ : 0 < μ.prob x) : 0 < ξ.prob x :=
  R.lt_of_lt_of_le (R.mul_pos hdom.w_pos hμ) (hdom.dom x)

/-- Two-component Bayesian mixture of semimeasures. -/
def mixSemimeasure {A : Nat} (w1 w2 : R) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 ≤ 1)
    (ξ1 ξ2 : Semimeasure A) : Semimeasure A where
  prob := fun x => w1 * ξ1.prob x + w2 * ξ2.prob x
  nonneg := fun x => by
    have h := R.add_le_add (R.mul_nonneg hw1 (ξ1.nonneg x)) (R.mul_nonneg hw2 (ξ2.nonneg x))
    rwa [R.add_zero] at h
  empty_le_one := by
    calc w1 * ξ1.prob [] + w2 * ξ2.prob []
        ≤ w1 * 1 + w2 * 1 := R.add_le_add (R.mul_le_mul_of_nonneg_left ξ1.empty_le_one hw1)
                                          (R.mul_le_mul_of_nonneg_left ξ2.empty_le_one hw2)
      _ = w1 + w2 := by rw [R.mul_one, R.mul_one]
      _ ≤ 1 := hsum
  sum_next_le := fun x => by
    rw [finSum_add, finSum_mul_left, finSum_mul_left]
    exact R.add_le_add (R.mul_le_mul_of_nonneg_left (ξ1.sum_next_le x) hw1)
                       (R.mul_le_mul_of_nonneg_left (ξ2.sum_next_le x) hw2)

theorem mixSemimeasure_dominates_left {A : Nat} {w1 w2 : R}
    (hw1_pos : 0 < w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 ≤ 1)
    (μ : Measure A) (ξ2 : Semimeasure A) :
    Dominates (mixSemimeasure w1 w2 hw1_pos.1 hw2 hsum μ.toSemimeasure ξ2) μ w1 where
  w_pos := hw1_pos
  w_le_one := R.le_trans (by have := R.add_le_add (R.le_refl w1) hw2; rwa [R.add_zero] at this) hsum
  dom := fun x => by
    change w1 * μ.prob x ≤ w1 * μ.prob x + w2 * ξ2.prob x
    have h := R.add_le_add (R.le_refl (w1 * μ.prob x)) (R.mul_nonneg hw2 (ξ2.nonneg x))
    rwa [R.add_zero] at h

/-! ### Active / Reactive Environments & Policies (AIXI Setting) -/

structure ReactiveEnv (Act Obs : Nat) where
  condProb : List (Fin (Act * Obs)) → Fin Act → Fin Obs → R
  nonneg : ∀ h a o, 0 ≤ condProb h a o
  sum_one : ∀ h a, finSum (fun o => condProb h a o) = 1

structure Policy (Act Obs : Nat) where
  actProb : List (Fin (Act * Obs)) → Fin Act → R
  nonneg : ∀ h a, 0 ≤ actProb h a
  sum_one : ∀ h, finSum (fun a => actProb h a) = 1

private def decodeAct {Act Obs : Nat} (_hO : 0 < Obs) (ao : Fin (Act * Obs)) : Fin Act :=
  ⟨ao.val / Obs, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ao.isLt (Nat.mul_comm Act Obs))⟩

private def decodeObs {Act Obs : Nat} (hO : 0 < Obs) (ao : Fin (Act * Obs)) : Fin Obs :=
  ⟨ao.val % Obs, Nat.mod_lt ao.val hO⟩

private def encodeAO {Act Obs : Nat} (a : Fin Act) (o : Fin Obs) : Fin (Act * Obs) :=
  ⟨a.val * Obs + o.val, by
    have h1 : a.val + 1 ≤ Act := a.isLt
    calc a.val * Obs + o.val < a.val * Obs + Obs := Nat.add_lt_add_left o.isLt _
      _ = (a.val + 1) * Obs := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ Act * Obs := Nat.mul_le_mul_right Obs h1⟩

private theorem finSum_prod {Act Obs : Nat} (_hO : 0 < Obs) (f : Fin (Act * Obs) → R) :
    finSum f = finSum (fun a : Fin Act => finSum (fun o : Fin Obs => f (encodeAO a o))) := by
  unfold finSum
  induction Act with
  | zero =>
    have hz : 0 * Obs = 0 := Nat.zero_mul Obs
    conv => lhs; arg 2; rw [hz]
    rfl
  | succ m ih =>
    have hmul : (m + 1) * Obs = m * Obs + Obs := by rw [Nat.add_mul, Nat.one_mul]
    conv => lhs; arg 2; rw [hmul]
    rw [rSum_split, rSum_succ, dite_eq_left (Nat.lt_succ_self m)]
    have hfirst : rSum (fun i => if h : i < (m + 1) * Obs then f ⟨i, h⟩ else 0) (m * Obs) =
                  rSum (fun a => if h : a < m then
                    rSum (fun o => if ho : o < Obs then f (encodeAO ⟨a, Nat.lt_succ_of_lt h⟩ ⟨o, ho⟩) else 0) Obs
                  else 0) m := by
      have hsub := ih (fun ao => f ⟨ao.val, Nat.lt_of_lt_of_le ao.isLt (by omega)⟩)
      have hleft : rSum (fun i => if h : i < (m + 1) * Obs then f ⟨i, h⟩ else 0) (m * Obs) =
                   rSum (fun i => if h : i < m * Obs then f ⟨i, Nat.lt_of_lt_of_le h (by omega)⟩ else 0) (m * Obs) :=
        rSum_congr (fun i hi => by rw [dite_eq_left hi, dite_eq_left (Nat.lt_of_lt_of_le hi (by omega))])
      rw [hleft, hsub]
      exact rSum_congr (fun a ha => by
        rw [dite_eq_left ha, dite_eq_left ha]
        exact rSum_congr (fun o ho => by rw [dite_eq_left ho, dite_eq_left ho]; rfl))
    have hsecond : rSum (fun i => if h : m * Obs + i < (m + 1) * Obs then f ⟨m * Obs + i, h⟩ else 0) Obs =
                   rSum (fun o => if ho : o < Obs then f (encodeAO ⟨m, Nat.lt_succ_self m⟩ ⟨o, ho⟩) else 0) Obs := by
      exact rSum_congr (fun i hi => by
        have hlt : m * Obs + i < (m + 1) * Obs := by rw [hmul]; exact Nat.add_lt_add_left hi (m * Obs)
        rw [dite_eq_left hi, dite_eq_left hlt]; rfl)
    rw [hfirst, hsecond]
    congr 1
    exact rSum_congr (fun a ha => by rw [dite_eq_left ha, dite_eq_left (Nat.lt_succ_of_lt ha)])

/-- Interaction history probability induced by a reactive environment and policy (recursive on reversed history). -/
private def inducedProbRev {Act Obs : Nat} (hO : 0 < Obs)
    (env : ReactiveEnv Act Obs) (π : Policy Act Obs) : List (Fin (Act * Obs)) → R
  | [] => 1
  | last :: revInit =>
    let init := revInit.reverse
    inducedProbRev hO env π revInit *
      π.actProb init (decodeAct hO last) *
      env.condProb init (decodeAct hO last) (decodeObs hO last)

def inducedProbPrefix {Act Obs : Nat} (hO : 0 < Obs) (env : ReactiveEnv Act Obs) (π : Policy Act Obs)
    (x : List (Fin (Act * Obs))) : R :=
  inducedProbRev hO env π x.reverse

theorem inducedProbPrefix_append {Act Obs : Nat} (hO : 0 < Obs)
    (env : ReactiveEnv Act Obs) (π : Policy Act Obs)
    (x : List (Fin (Act * Obs))) (ao : Fin (Act * Obs)) :
    inducedProbPrefix hO env π (x ++ [ao]) =
    inducedProbPrefix hO env π x *
      π.actProb x (decodeAct hO ao) *
      env.condProb x (decodeAct hO ao) (decodeObs hO ao) := by
  unfold inducedProbPrefix
  rw [List.reverse_append]
  change inducedProbRev hO env π (ao :: x.reverse) = _
  change inducedProbRev hO env π x.reverse *
         π.actProb x.reverse.reverse (decodeAct hO ao) *
         env.condProb x.reverse.reverse (decodeAct hO ao) (decodeObs hO ao) = _
  rw [List.reverse_reverse]

def reactiveMeasure {Act Obs : Nat} (hO : 0 < Obs)
    (env : ReactiveEnv Act Obs) (π : Policy Act Obs) : Measure (Act * Obs) where
  prob := inducedProbPrefix hO env π
  nonneg := fun x => by
    unfold inducedProbPrefix
    induction x.reverse with
    | nil => change (0 : R) ≤ 1; exact R.zero_lt_one.1
    | cons last revInit ih =>
      unfold inducedProbRev
      exact R.mul_nonneg (R.mul_nonneg ih (π.nonneg _ _)) (env.nonneg _ _ _)
  empty_one := rfl
  sum_next := fun x => by
    rw [finSum_congr (fun ao => inducedProbPrefix_append hO env π x ao)]
    rw [finSum_prod hO]
    have hinner : ∀ a : Fin Act,
        finSum (fun o : Fin Obs =>
          inducedProbPrefix hO env π x * π.actProb x (decodeAct hO (encodeAO a o)) *
          env.condProb x (decodeAct hO (encodeAO a o)) (decodeObs hO (encodeAO a o))) =
        inducedProbPrefix hO env π x * π.actProb x a := by
      intro a
      have hdec : ∀ o : Fin Obs,
          decodeAct hO (encodeAO a o) = a ∧ decodeObs hO (encodeAO a o) = o := by
        intro o
        constructor
        · apply Fin.ext; unfold decodeAct encodeAO; dsimp only
          have h1 : (a.val * Obs + o.val) / Obs = a.val + o.val / Obs := by
            rw [Nat.mul_comm, Nat.mul_add_div hO]
          rw [h1, Nat.div_eq_of_lt o.isLt, Nat.add_zero]
        · apply Fin.ext; unfold decodeObs encodeAO; dsimp only
          rw [Nat.mul_comm a.val Obs, Nat.mul_add_mod, Nat.mod_eq_of_lt o.isLt]
      rw [finSum_congr (fun o => by rw [(hdec o).1, (hdec o).2])]
      rw [finSum_mul_left, env.sum_one x a, R.mul_one]
    rw [finSum_congr hinner, finSum_mul_left, π.sum_one x, R.mul_one]

/-! ## Section 4: Multi-Step KL Divergence, Chain Rule, Hellinger, TV, and Value Error -/

private noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def klTerm (p q : R) : R :=
  if h : 0 < p ∧ 0 < q then
    p * R.ln (R.divPos p q h.2) (R.divPos_pos h.1 h.2)
  else 0

theorem klTerm_of_pos {p q : R} (hp : 0 < p) (hq : 0 < q) :
    klTerm p q = p * R.ln (R.divPos p q hq) (R.divPos_pos hp hq) :=
  dite_eq_left ⟨hp, hq⟩

theorem klTerm_of_zero {q : R} : klTerm 0 q = 0 :=
  dite_eq_right (fun h => h.1.2 rfl)

theorem klTerm_ge_sub {p q : R} (hp : 0 ≤ p) (hq : 0 ≤ q) (habs : 0 < p → 0 < q) :
    p - q ≤ klTerm p q := by
  by_cases hpos : 0 < p
  · have hqpos : 0 < q := habs hpos
    rw [klTerm_of_pos hpos hqpos]
    have hln : R.ln (R.divPos q p hpos) (R.divPos_pos hqpos hpos) ≤ R.divPos q p hpos - 1 :=
      R.ln_le_sub_one (R.divPos_pos hqpos hpos)
    have hinv_eq : R.divPos q p hpos = R.invPos (R.divPos p q hqpos) (R.divPos_pos hpos hqpos) := by
      have hprod : R.divPos p q hqpos * R.divPos q p hpos = 1 := R.divPos_mul_divPos_comm_eq_one hpos hqpos
      have h2 := congrArg (R.invPos (R.divPos p q hqpos) (R.divPos_pos hpos hqpos) * ·) hprod
      rw [← R.mul_assoc, R.mul_comm (R.invPos _ _), R.mul_invPos, R.one_mul, R.mul_one] at h2
      exact h2
    have hneg_ln : -R.ln (R.divPos p q hqpos) (R.divPos_pos hpos hqpos) ≤ R.divPos q p hpos - 1 := by
      rw [← R.ln_invPos (R.divPos_pos hpos hqpos), R.ln_proof_irrel _ (R.divPos_pos hqpos hpos) hinv_eq.symm]
      exact hln
    have h1 := R.neg_le_neg hneg_ln
    rw [R.neg_neg] at h1
    have h2 := R.mul_le_mul_of_nonneg_left h1 hpos.1
    have hl : p * -(R.divPos q p hpos - 1) = p - q := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.left_distrib, R.mul_neg, R.mul_one,
          R.mul_comm p (R.divPos q p hpos), R.divPos_mul_cancel, R.add_comm, R.sub_eq_add_neg]
    rwa [hl] at h2
  · have hp0 : p = 0 := R.eq_zero_of_not_pos hp hpos
    rw [hp0, klTerm_of_zero, R.sub_eq_add_neg, R.zero_add]
    have h := R.neg_le_neg hq
    have hneg0 : -(0 : R) = 0 := by
      have := R.add_neg (0 : R); rwa [R.zero_add] at this
    rwa [hneg0] at h

theorem kl_nonneg_finSum {A : Nat} {p q : Fin A → R}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (habs : ∀ a, 0 < p a → 0 < q a)
    (hp1 : finSum p = 1) (hq1 : finSum q ≤ 1) :
    0 ≤ finSum (fun a => klTerm (p a) (q a)) := by
  have h1 : finSum p - finSum q ≤ finSum (fun a => klTerm (p a) (q a)) := by
    rw [← finSum_sub]
    exact finSum_mono (fun a => klTerm_ge_sub (hp a) (hq a) (habs a))
  have h2 : 0 ≤ finSum p - finSum q := by
    rw [hp1]; exact R.sub_nonneg_iff.mpr hq1
  exact R.le_trans h2 h1

theorem kl_nonneg_strSum {A k : Nat} {p q : List (Fin A) → R}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (habs : ∀ x, 0 < p x → 0 < q x)
    (hp1 : strSum A k p = 1) (hq1 : strSum A k q ≤ 1) :
    0 ≤ strSum A k (fun x => klTerm (p x) (q x)) := by
  have hsub : strSum A k (fun x => p x - q x) = strSum A k p - strSum A k q := by
    have hneg : ∀ f : List (Fin A) → R, strSum A k (fun x => -f x) = -strSum A k f := by
      intro f
      have h1 := strSum_mul_left (A := A) (k := k) (-1) f
      have h2 : ∀ x, (-1 : R) * f x = -f x := fun x => by rw [R.neg_mul, R.one_mul]
      rw [strSum_congr (fun x _ => h2 x), R.neg_mul, R.one_mul] at h1
      exact h1
    rw [strSum_congr (fun x _ => R.sub_eq_add_neg (p x) (q x)), strSum_add, hneg q, R.sub_eq_add_neg]
  have h1 : strSum A k p - strSum A k q ≤ strSum A k (fun x => klTerm (p x) (q x)) := by
    rw [← hsub]
    exact strSum_mono (fun x _ => klTerm_ge_sub (hp x) (hq x) (habs x))
  have h2 : 0 ≤ strSum A k p - strSum A k q := by
    rw [hp1]; exact R.sub_nonneg_iff.mpr hq1
  exact R.le_trans h2 h1

/-- Total n-step KL divergence `D_KL(μ_{1:n} || ξ_{1:n})`. -/
noncomputable def totalKL {A : Nat} (μ : Measure A) (ξ : Semimeasure A) (n : Nat) : R :=
  strSum A n (fun x => klTerm (μ.prob x) (ξ.prob x))

/-- Expected 1-step conditional KL divergence `d_s = E_μ[D_KL(μ(·|x_{<s}) || ξ(·|x_{<s}))]`. -/
noncomputable def stepKL {A : Nat} (μ : Measure A) (ξ : Semimeasure A) (s : Nat) : R :=
  strSum A s (fun x =>
    if hx : 0 < μ.prob x ∧ 0 < ξ.prob x then
      μ.prob x * finSum (fun a =>
        klTerm (R.divPos (μ.prob (x ++ [a])) (μ.prob x) hx.1)
               (R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hx.2))
    else 0)

/-- Expected h-step conditional KL divergence `D_t(h) = E_μ[D_KL(μ(x_{t:t+h-1}|x_{<t}) || ξ(x_{t:t+h-1}|x_{<t}))]`. -/
noncomputable def multiStepKL {A : Nat} (μ : Measure A) (ξ : Semimeasure A) (t h : Nat) : R :=
  strSum A t (fun x =>
    if hx : 0 < μ.prob x ∧ 0 < ξ.prob x then
      μ.prob x * strSum A h (fun y =>
        klTerm (R.divPos (μ.prob (x ++ y)) (μ.prob x) hx.1)
               (R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hx.2))
    else 0)

theorem stepKL_nonneg {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (s : Nat) : 0 ≤ stepKL μ ξ s := by
  unfold stepKL
  apply strSum_nonneg
  intro x _
  by_cases hx : 0 < μ.prob x ∧ 0 < ξ.prob x
  · rw [dite_eq_left hx]
    apply R.mul_nonneg hx.1.1
    apply kl_nonneg_finSum
    · intro a; exact R.divPos_nonneg (μ.nonneg _) hx.1
    · intro a; exact R.divPos_nonneg (ξ.nonneg _) hx.2
    · intro a hpa
      have hμa : 0 < μ.prob (x ++ [a]) := by
        have h := R.mul_pos hpa hx.1; rwa [R.divPos_mul_cancel] at h
      exact R.divPos_pos (hdom.xi_pos_of_mu_pos hμa) hx.2
    · rw [finSum_congr (fun a => rfl)]
      unfold R.divPos; rw [finSum_mul_right, μ.sum_next x, R.mul_invPos]
    · unfold R.divPos; rw [finSum_mul_right]
      have h := R.mul_le_mul_of_nonneg_right (ξ.sum_next_le x) (R.invPos_pos _ hx.2).1
      rwa [R.mul_invPos] at h
  · rw [dite_eq_right hx]; exact R.le_refl 0

theorem totalKL_le_ln_inv {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (n : Nat) :
    totalKL μ ξ n ≤ R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
  unfold totalKL
  have hln_nn : 0 ≤ R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
    apply R.ln_nonneg_of_one_le (R.invPos_pos w hdom.w_pos)
    have h1 := R.invPos_le_invPos hdom.w_pos R.zero_lt_one hdom.w_le_one
    have hinv1 : R.invPos 1 R.zero_lt_one = 1 := by
      have := R.mul_invPos 1 R.zero_lt_one; rwa [R.one_mul] at this
    rwa [hinv1] at h1
  have hpt : ∀ x : List (Fin A),
      klTerm (μ.prob x) (ξ.prob x) ≤ μ.prob x * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
    intro x
    by_cases hμ : 0 < μ.prob x
    · have hξ : 0 < ξ.prob x := hdom.xi_pos_of_mu_pos hμ
      rw [klTerm_of_pos hμ hξ]
      apply R.mul_le_mul_of_nonneg_left _ hμ.1
      apply R.ln_mono (R.divPos_pos hμ hξ) (R.invPos_pos w hdom.w_pos)
      have h1 : μ.prob x * R.invPos (ξ.prob x) hξ ≤ μ.prob x * R.invPos (w * μ.prob x) (R.mul_pos hdom.w_pos hμ) :=
        R.mul_le_mul_of_nonneg_left (R.invPos_le_invPos (R.mul_pos hdom.w_pos hμ) hξ (hdom.dom x)) hμ.1
      have h2 : μ.prob x * R.invPos (w * μ.prob x) (R.mul_pos hdom.w_pos hμ) = R.invPos w hdom.w_pos := by
        let u := w * μ.prob x
        have hu : 0 < u := R.mul_pos hdom.w_pos hμ
        have h3 : u * (μ.prob x * R.invPos u hu) = u * R.invPos w hdom.w_pos := by
          change (w * μ.prob x) * (μ.prob x * R.invPos (w * μ.prob x) hu) = (w * μ.prob x) * R.invPos w hdom.w_pos
          rw [R.mul_comm (μ.prob x) (R.invPos (w * μ.prob x) hu), ← R.mul_assoc, R.mul_invPos, R.one_mul,
              R.mul_comm w (μ.prob x), R.mul_assoc, R.mul_invPos, R.mul_one]
        have h4 : (R.invPos u hu * u) * (μ.prob x * R.invPos u hu) = (R.invPos u hu * u) * R.invPos w hdom.w_pos := by
          rw [R.mul_assoc (R.invPos u hu) u (μ.prob x * R.invPos u hu),
              R.mul_assoc (R.invPos u hu) u (R.invPos w hdom.w_pos), h3]
        rw [R.mul_comm (R.invPos u hu) u, R.mul_invPos, R.one_mul, R.one_mul] at h4
        exact h4
      exact h2 ▸ h1
    · have hμ0 : μ.prob x = 0 := R.eq_zero_of_not_pos (μ.nonneg x) hμ
      rw [hμ0, klTerm_of_zero, R.zero_mul]; exact R.le_refl 0
  calc strSum A n (fun x => klTerm (μ.prob x) (ξ.prob x))
      ≤ strSum A n (fun x => μ.prob x * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos)) :=
        strSum_mono (fun x _ => hpt x)
    _ = strSum A n μ.prob * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := strSum_mul_right _ _
    _ = R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by rw [μ.strSum_one n, R.one_mul]

/-- Exact 1-step chain rule identity: `totalKL μ ξ (n + 1) = totalKL μ ξ n + stepKL μ ξ n`. -/
theorem totalKL_succ {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (n : Nat) :
    totalKL μ ξ (n + 1) = totalKL μ ξ n + stepKL μ ξ n := by
  unfold totalKL stepKL
  change strSum A n (fun x => finSum (fun a => klTerm (μ.prob (x ++ [a])) (ξ.prob (x ++ [a])))) = _
  rw [← strSum_add]
  apply strSum_congr
  intro x _
  by_cases hμ : 0 < μ.prob x
  · have hξ : 0 < ξ.prob x := hdom.xi_pos_of_mu_pos hμ
    rw [dite_eq_left ⟨hμ, hξ⟩, klTerm_of_pos hμ hξ]
    have hsplit : ∀ a : Fin A,
        klTerm (μ.prob (x ++ [a])) (ξ.prob (x ++ [a])) =
        μ.prob (x ++ [a]) * R.ln (R.divPos (μ.prob x) (ξ.prob x) hξ) (R.divPos_pos hμ hξ) +
        μ.prob x * klTerm (R.divPos (μ.prob (x ++ [a])) (μ.prob x) hμ)
                          (R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ) := by
      intro a
      by_cases hμa : 0 < μ.prob (x ++ [a])
      · have hξa : 0 < ξ.prob (x ++ [a]) := hdom.xi_pos_of_mu_pos hμa
        have hpa : 0 < R.divPos (μ.prob (x ++ [a])) (μ.prob x) hμ := R.divPos_pos hμa hμ
        have hqa : 0 < R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ := R.divPos_pos hξa hξ
        rw [klTerm_of_pos hμa hξa, klTerm_of_pos hpa hqa]
        have hmul_p : μ.prob x * R.divPos (μ.prob (x ++ [a])) (μ.prob x) hμ = μ.prob (x ++ [a]) := by
          rw [R.mul_comm, R.divPos_mul_cancel]
        rw [← R.mul_assoc, hmul_p, ← R.left_distrib]
        congr 1
        rw [← R.ln_mul (R.divPos_pos hμ hξ) (R.divPos_pos hpa hqa)]
        apply R.ln_proof_irrel
        have hratio : R.divPos (μ.prob x) (ξ.prob x) hξ *
                      R.divPos (R.divPos (μ.prob (x ++ [a])) (μ.prob x) hμ)
                               (R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ) hqa =
                      R.divPos (μ.prob (x ++ [a])) (ξ.prob (x ++ [a])) hξa := by
          have h1 : R.divPos (μ.prob x) (ξ.prob x) hξ * R.divPos (μ.prob (x ++ [a])) (μ.prob x) hμ =
                    R.divPos (μ.prob (x ++ [a])) (ξ.prob x) hξ := by
            unfold R.divPos
            calc μ.prob x * R.invPos (ξ.prob x) hξ * (μ.prob (x ++ [a]) * R.invPos (μ.prob x) hμ)
                = (μ.prob x * R.invPos (μ.prob x) hμ) * (μ.prob (x ++ [a]) * R.invPos (ξ.prob x) hξ) := by
                  rw [R.mul_assoc (μ.prob x), ← R.mul_assoc (R.invPos (ξ.prob x) hξ),
                      R.mul_comm (R.invPos (ξ.prob x) hξ) (μ.prob (x ++ [a])),
                      R.mul_assoc (μ.prob (x ++ [a])), R.mul_comm (R.invPos (ξ.prob x) hξ) (R.invPos (μ.prob x) hμ),
                      ← R.mul_assoc (μ.prob (x ++ [a])), R.mul_comm (μ.prob (x ++ [a])) (R.invPos (μ.prob x) hμ),
                      R.mul_assoc (R.invPos (μ.prob x) hμ), ← R.mul_assoc (μ.prob x)]
              _ = μ.prob (x ++ [a]) * R.invPos (ξ.prob x) hξ := by rw [R.mul_invPos, R.one_mul]
          have h2 : R.divPos (μ.prob (x ++ [a])) (ξ.prob x) hξ *
                    R.invPos (R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ) hqa =
                    R.divPos (μ.prob (x ++ [a])) (ξ.prob (x ++ [a])) hξa := by
            have hinv : R.invPos (R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ) hqa =
                        R.divPos (ξ.prob x) (ξ.prob (x ++ [a])) hξa := by
              have hprod : R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ *
                           R.divPos (ξ.prob x) (ξ.prob (x ++ [a])) hξa = 1 :=
                R.divPos_mul_divPos_comm_eq_one hξa hξ
              have hc := congrArg (R.invPos (R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ) hqa * ·) hprod
              rw [← R.mul_assoc, R.mul_comm (R.invPos _ _), R.mul_invPos, R.one_mul, R.mul_one] at hc
              exact hc.symm
            rw [hinv, R.divPos_mul_divPos]
            unfold R.divPos
            have hinv2 : R.invPos (ξ.prob x * ξ.prob (x ++ [a])) (R.mul_pos hξ hξa) =
                         R.invPos (ξ.prob x) hξ * R.invPos (ξ.prob (x ++ [a])) hξa := by
              have hprod : (ξ.prob x * ξ.prob (x ++ [a])) *
                           (R.invPos (ξ.prob x) hξ * R.invPos (ξ.prob (x ++ [a])) hξa) = 1 := by
                rw [R.mul_assoc (ξ.prob x), ← R.mul_assoc (ξ.prob (x ++ [a])), R.mul_comm (ξ.prob (x ++ [a])),
                    R.mul_assoc (R.invPos (ξ.prob x) hξ), ← R.mul_assoc (ξ.prob x),
                    R.mul_invPos, R.one_mul, R.mul_invPos]
              have hc := congrArg (R.invPos (ξ.prob x * ξ.prob (x ++ [a])) (R.mul_pos hξ hξa) * ·) hprod
              rw [← R.mul_assoc, R.mul_comm (R.invPos _ _), R.mul_invPos, R.one_mul, R.mul_one] at hc
              exact hc.symm
            rw [hinv2, R.mul_assoc (μ.prob (x ++ [a])), ← R.mul_assoc (ξ.prob x), R.mul_invPos, R.one_mul]
          calc R.divPos (μ.prob x) (ξ.prob x) hξ *
               R.divPos (R.divPos (μ.prob (x ++ [a])) (μ.prob x) hμ)
                        (R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ) hqa
              = (R.divPos (μ.prob x) (ξ.prob x) hξ * R.divPos (μ.prob (x ++ [a])) (μ.prob x) hμ) *
                R.invPos (R.divPos (ξ.prob (x ++ [a])) (ξ.prob x) hξ) hqa := by
                  unfold R.divPos; rw [← R.mul_assoc]
            _ = R.divPos (μ.prob (x ++ [a])) (ξ.prob (x ++ [a])) hξa := by rw [h1, h2]
        exact hratio.symm
      · have hμa0 : μ.prob (x ++ [a]) = 0 := R.eq_zero_of_not_pos (μ.nonneg _) hμa
        rw [hμa0, klTerm_of_zero, R.zero_mul, R.zero_add]
        have hdiv0 : R.divPos 0 (μ.prob x) hμ = 0 := by unfold R.divPos; rw [R.zero_mul]
        rw [hdiv0, klTerm_of_zero, R.mul_zero]
    rw [finSum_congr hsplit, finSum_add, finSum_mul_right, μ.sum_next x, finSum_mul_left]
  · have hμ0 : μ.prob x = 0 := R.eq_zero_of_not_pos (μ.nonneg x) hμ
    have hnot : ¬ (0 < μ.prob x ∧ 0 < ξ.prob x) := fun h => hμ h.1
    rw [dite_eq_right hnot, hμ0, klTerm_of_zero, R.add_zero]
    have hall0 : ∀ a : Fin A, klTerm (μ.prob (x ++ [a])) (ξ.prob (x ++ [a])) = 0 := by
      intro a
      have hsum0 : finSum (fun b => μ.prob (x ++ [b])) = 0 := by rw [μ.sum_next x, hμ0]
      have ha_le : μ.prob (x ++ [a]) ≤ 0 := by
        rw [← hsum0]
        -- Each term of finSum is ≥ 0, so any single term ≤ finSum
        have hterm_le : ∀ {B : Nat} (f : Fin B → R), (∀ b, 0 ≤ f b) → ∀ b, f b ≤ finSum f := by
          intro B f hf b
          unfold finSum
          have haux : ∀ (n : Nat) (i : Nat), i < n → (∀ j, j < n → 0 ≤ (if h : j < B then f ⟨j, h⟩ else 0)) →
              (if h : i < B then f ⟨i, h⟩ else 0) ≤ rSum (fun j => if h : j < B then f ⟨j, h⟩ else 0) n := by
            intro n
            induction n with
            | zero => intro i hi; omega
            | succ m ih =>
              intro i hi hnn
              rw [rSum_succ]
              by_cases him : i < m
              · have h1 := ih i him (fun j hj => hnn j (Nat.lt_succ_of_lt hj))
                have h2 := R.add_le_add h1 (hnn m (Nat.lt_succ_self m))
                rwa [R.add_zero] at h2
              · have heq : i = m := by omega
                rw [heq]
                have h1 := rSum_nonneg (fun j hj => hnn j (Nat.lt_succ_of_lt hj))
                have h2 := R.add_le_add h1 (R.le_refl (if h : m < B then f ⟨m, h⟩ else 0))
                rwa [R.zero_add] at h2
          have h := haux B b.val b.isLt (fun j hj => by rw [dite_eq_left hj]; exact hf ⟨j, hj⟩)
          rwa [dite_eq_left b.isLt] at h
        exact hterm_le (fun b => μ.prob (x ++ [b])) (fun b => μ.nonneg _) a
      have ha0 : μ.prob (x ++ [a]) = 0 := R.le_antisymm ha_le (μ.nonneg _)
      rw [ha0, klTerm_of_zero]
    rw [finSum_congr hall0]
    unfold finSum
    have h0 : rSum (fun i => if _ : i < A then (0 : R) else 0) A = rSum (fun _ => (0 : R)) A :=
      rSum_congr (fun i hi => by rw [dite_eq_left hi])
    rw [h0, rSum_const, R.mul_zero]

/-- Exact total chain rule: `totalKL μ ξ n = totalKL μ ξ 0 + ∑_{s < n} stepKL μ ξ s`. -/
theorem totalKL_eq_zero_add_sum_stepKL {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (n : Nat) :
    totalKL μ ξ n = totalKL μ ξ 0 + rSum (stepKL μ ξ) n := by
  induction n with
  | zero => rw [rSum_zero, R.add_zero]
  | succ m ih => rw [totalKL_succ μ ξ hdom m, rSum_succ, ih, R.add_assoc]

theorem sum_stepKL_le_ln_inv {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (n : Nat) :
    rSum (stepKL μ ξ) n ≤ R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
  have h0 : 0 ≤ totalKL μ ξ 0 := by
    unfold totalKL; change 0 ≤ klTerm (μ.prob []) (ξ.prob [])
    have h1 := klTerm_ge_sub (μ.nonneg []) (ξ.nonneg []) (fun hp => hdom.xi_pos_of_mu_pos hp)
    have h2 : 0 ≤ μ.prob [] - ξ.prob [] := by rw [μ.empty_one]; exact R.sub_nonneg_iff.mpr ξ.empty_le_one
    exact R.le_trans h2 h1
  have hle : rSum (stepKL μ ξ) n ≤ totalKL μ ξ n := by
    rw [totalKL_eq_zero_add_sum_stepKL μ ξ hdom n]
    have h := R.add_le_add h0 (R.le_refl (rSum (stepKL μ ξ) n))
    rwa [R.zero_add] at h
  exact R.le_trans hle (totalKL_le_ln_inv μ ξ hdom n)

/-- Exact multi-step chain rule: `multiStepKL μ ξ t h = ∑_{j < h} stepKL μ ξ (t + j)`. -/
theorem multiStepKL_eq_sum_stepKL {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (t h : Nat) :
    multiStepKL μ ξ t h = rSum (fun j => stepKL μ ξ (t + j)) h := by
  -- First show: totalKL μ ξ (t + h) = totalKL μ ξ t + multiStepKL μ ξ t h
  have htot : totalKL μ ξ (t + h) = totalKL μ ξ t + multiStepKL μ ξ t h := by
    unfold totalKL multiStepKL
    rw [strSum_split A t h, ← strSum_add]
    apply strSum_congr
    intro x _
    by_cases hμ : 0 < μ.prob x
    · have hξ : 0 < ξ.prob x := hdom.xi_pos_of_mu_pos hμ
      rw [dite_eq_left ⟨hμ, hξ⟩, klTerm_of_pos hμ hξ]
      have hsplit : ∀ y : List (Fin A),
          klTerm (μ.prob (x ++ y)) (ξ.prob (x ++ y)) =
          μ.prob (x ++ y) * R.ln (R.divPos (μ.prob x) (ξ.prob x) hξ) (R.divPos_pos hμ hξ) +
          μ.prob x * klTerm (R.divPos (μ.prob (x ++ y)) (μ.prob x) hμ)
                            (R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hξ) := by
        intro y
        by_cases hμy : 0 < μ.prob (x ++ y)
        · have hξy : 0 < ξ.prob (x ++ y) := hdom.xi_pos_of_mu_pos hμy
          have hpy : 0 < R.divPos (μ.prob (x ++ y)) (μ.prob x) hμ := R.divPos_pos hμy hμ
          have hqy : 0 < R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hξ := R.divPos_pos hξy hξ
          rw [klTerm_of_pos hμy hξy, klTerm_of_pos hpy hqy]
          have hmul_p : μ.prob x * R.divPos (μ.prob (x ++ y)) (μ.prob x) hμ = μ.prob (x ++ y) := by
            rw [R.mul_comm, R.divPos_mul_cancel]
          rw [← R.mul_assoc, hmul_p, ← R.left_distrib]
          congr 1
          rw [← R.ln_mul (R.divPos_pos hμ hξ) (R.divPos_pos hpy hqy)]
          apply R.ln_proof_irrel
          have h1 : R.divPos (μ.prob x) (ξ.prob x) hξ * R.divPos (μ.prob (x ++ y)) (μ.prob x) hμ =
                    R.divPos (μ.prob (x ++ y)) (ξ.prob x) hξ := by
            unfold R.divPos
            calc μ.prob x * R.invPos (ξ.prob x) hξ * (μ.prob (x ++ y) * R.invPos (μ.prob x) hμ)
                = (μ.prob x * R.invPos (μ.prob x) hμ) * (μ.prob (x ++ y) * R.invPos (ξ.prob x) hξ) := by
                  rw [R.mul_assoc (μ.prob x), ← R.mul_assoc (R.invPos (ξ.prob x) hξ),
                      R.mul_comm (R.invPos (ξ.prob x) hξ) (μ.prob (x ++ y)),
                      R.mul_assoc (μ.prob (x ++ y)), R.mul_comm (R.invPos (ξ.prob x) hξ) (R.invPos (μ.prob x) hμ),
                      ← R.mul_assoc (μ.prob (x ++ y)), R.mul_comm (μ.prob (x ++ y)) (R.invPos (μ.prob x) hμ),
                      R.mul_assoc (R.invPos (μ.prob x) hμ), ← R.mul_assoc (μ.prob x)]
              _ = μ.prob (x ++ y) * R.invPos (ξ.prob x) hξ := by rw [R.mul_invPos, R.one_mul]
          have h2 : R.divPos (μ.prob (x ++ y)) (ξ.prob x) hξ *
                    R.invPos (R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hξ) hqy =
                    R.divPos (μ.prob (x ++ y)) (ξ.prob (x ++ y)) hξy := by
            have hinv : R.invPos (R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hξ) hqy =
                        R.divPos (ξ.prob x) (ξ.prob (x ++ y)) hξy := by
              have hprod : R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hξ *
                           R.divPos (ξ.prob x) (ξ.prob (x ++ y)) hξy = 1 :=
                R.divPos_mul_divPos_comm_eq_one hξy hξ
              have hc := congrArg (R.invPos (R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hξ) hqy * ·) hprod
              rw [← R.mul_assoc, R.mul_comm (R.invPos _ _), R.mul_invPos, R.one_mul, R.mul_one] at hc
              exact hc.symm
            rw [hinv, R.divPos_mul_divPos]
            unfold R.divPos
            have hinv2 : R.invPos (ξ.prob x * ξ.prob (x ++ y)) (R.mul_pos hξ hξy) =
                         R.invPos (ξ.prob x) hξ * R.invPos (ξ.prob (x ++ y)) hξy := by
              have hprod : (ξ.prob x * ξ.prob (x ++ y)) *
                           (R.invPos (ξ.prob x) hξ * R.invPos (ξ.prob (x ++ y)) hξy) = 1 := by
                rw [R.mul_assoc (ξ.prob x), ← R.mul_assoc (ξ.prob (x ++ y)), R.mul_comm (ξ.prob (x ++ y)),
                    R.mul_assoc (R.invPos (ξ.prob x) hξ), ← R.mul_assoc (ξ.prob x),
                    R.mul_invPos, R.one_mul, R.mul_invPos]
              have hc := congrArg (R.invPos (ξ.prob x * ξ.prob (x ++ y)) (R.mul_pos hξ hξy) * ·) hprod
              rw [← R.mul_assoc, R.mul_comm (R.invPos _ _), R.mul_invPos, R.one_mul, R.mul_one] at hc
              exact hc.symm
            rw [hinv2, R.mul_assoc (μ.prob (x ++ y)), ← R.mul_assoc (ξ.prob x), R.mul_invPos, R.one_mul]
          symm
          calc R.divPos (μ.prob x) (ξ.prob x) hξ *
               R.divPos (R.divPos (μ.prob (x ++ y)) (μ.prob x) hμ)
                        (R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hξ) hqy
              = (R.divPos (μ.prob x) (ξ.prob x) hξ * R.divPos (μ.prob (x ++ y)) (μ.prob x) hμ) *
                R.invPos (R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hξ) hqy := by
                  unfold R.divPos; rw [← R.mul_assoc]
            _ = R.divPos (μ.prob (x ++ y)) (ξ.prob (x ++ y)) hξy := by rw [h1, h2]
        · have hμy0 : μ.prob (x ++ y) = 0 := R.eq_zero_of_not_pos (μ.nonneg _) hμy
          rw [hμy0, klTerm_of_zero, R.zero_mul, R.zero_add]
          have hdiv0 : R.divPos 0 (μ.prob x) hμ = 0 := by unfold R.divPos; rw [R.zero_mul]
          rw [hdiv0, klTerm_of_zero, R.mul_zero]
      rw [strSum_congr (fun y _ => hsplit y), strSum_add, strSum_mul_right, μ.strSum_eq x h, strSum_mul_left]
    · have hμ0 : μ.prob x = 0 := R.eq_zero_of_not_pos (μ.nonneg x) hμ
      have hnot : ¬ (0 < μ.prob x ∧ 0 < ξ.prob x) := fun h => hμ h.1
      rw [dite_eq_right hnot, hμ0, klTerm_of_zero, R.add_zero]
      have hzero_all : ∀ k (z : List (Fin A)), μ.prob z = 0 →
          strSum A k (fun y => klTerm (μ.prob (z ++ y)) (ξ.prob (z ++ y))) = 0 := by
        intro k
        induction k with
        | zero => intro z hz; change klTerm (μ.prob (z ++ [])) (ξ.prob (z ++ [])) = 0; simp [hz, klTerm_of_zero]
        | succ m ihm =>
          intro z hz
          have h1 : strSum A (m + 1) (fun y => klTerm (μ.prob (z ++ y)) (ξ.prob (z ++ y))) =
                    finSum (fun a => strSum A m (fun y => klTerm (μ.prob ((z ++ [a]) ++ y)) (ξ.prob ((z ++ [a]) ++ y)))) := by
            have hsp := strSum_split A 1 m (fun y => klTerm (μ.prob (z ++ y)) (ξ.prob (z ++ y)))
            have heq1 : 1 + m = m + 1 := by omega
            rw [← heq1, hsp]
            change finSum (fun a => strSum A m (fun y => klTerm (μ.prob (z ++ ([a] ++ y))) (ξ.prob (z ++ ([a] ++ y))))) = _
            exact finSum_congr (fun a => strSum_congr (fun y _ => by simp [List.append_assoc]))
          rw [h1]
          have hchild : ∀ a : Fin A, μ.prob (z ++ [a]) = 0 := by
            intro a
            have hsum0 : finSum (fun b => μ.prob (z ++ [b])) = 0 := by rw [μ.sum_next z, hz]
            have ha_le : μ.prob (z ++ [a]) ≤ 0 := by
              rw [← hsum0]
              unfold finSum
              have haux : ∀ (n : Nat) (i : Nat), i < n →
                  (∀ j, j < n → 0 ≤ (if h : j < A then μ.prob (z ++ [⟨j, h⟩]) else 0)) →
                  (if h : i < A then μ.prob (z ++ [⟨i, h⟩]) else 0) ≤
                  rSum (fun j => if h : j < A then μ.prob (z ++ [⟨j, h⟩]) else 0) n := by
                intro n
                induction n with
                | zero => intro i hi; omega
                | succ r ihr =>
                  intro i hi hnn
                  rw [rSum_succ]
                  by_cases hir : i < r
                  · have h2 := R.add_le_add (ihr i hir (fun j hj => hnn j (Nat.lt_succ_of_lt hj)))
                                            (hnn r (Nat.lt_succ_self r))
                    rwa [R.add_zero] at h2
                  · have heq : i = r := by omega
                    rw [heq]
                    have h2 := R.add_le_add (rSum_nonneg (fun j hj => hnn j (Nat.lt_succ_of_lt hj)))
                                            (R.le_refl (if h : r < A then μ.prob (z ++ [⟨r, h⟩]) else 0))
                    rwa [R.zero_add] at h2
              have h2 := haux A a.val a.isLt (fun j hj => by rw [dite_eq_left hj]; exact μ.nonneg _)
              rwa [dite_eq_left a.isLt] at h2
            exact R.le_antisymm ha_le (μ.nonneg _)
          rw [finSum_congr (fun a => ihm (z ++ [a]) (hchild a))]
          unfold finSum
          rw [rSum_congr (fun i hi => by rw [dite_eq_left hi]), rSum_const, R.mul_zero]
      exact hzero_all h x hμ0
  have h1 := totalKL_eq_zero_add_sum_stepKL μ ξ hdom (t + h)
  have h2 := totalKL_eq_zero_add_sum_stepKL μ ξ hdom t
  rw [htot, h2, rSum_split] at h1
  let B := totalKL μ ξ 0 + rSum (stepKL μ ξ) t
  have h1' : B + multiStepKL μ ξ t h = B + rSum (fun i => stepKL μ ξ (t + i)) h := by
    dsimp only [B]; rw [← R.add_assoc (totalKL μ ξ 0) (rSum (stepKL μ ξ) t)] at h1; exact h1
  have hcancel : (multiStepKL μ ξ t h + B) + -B = (rSum (fun i => stepKL μ ξ (t + i)) h + B) + -B := by
    rw [R.add_comm (multiStepKL μ ξ t h) B, R.add_comm (rSum (fun i => stepKL μ ξ (t + i)) h) B, h1']
  rw [R.add_assoc (multiStepKL μ ξ t h), R.add_assoc (rSum (fun i => stepKL μ ξ (t + i)) h),
      R.add_neg, R.add_zero, R.add_zero] at hcancel
  exact hcancel

/-! ### Hellinger Distance, Total Variation Distance, and Bounded-Reward Value Error -/

/-- Squared Hellinger distance between distribution `p` and semimeasure `q` on length-`h` strings. -/
noncomputable def hellingerSq {A : Nat} (h : Nat) (p q : List (Fin A) → R)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) : R :=
  strSum A h (fun y => (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) *
                       (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)))

/-- Total variation distance `TV(p, q) = (1/2) ∑ |p(y) - q(y)|`. -/
noncomputable def tvDist {A : Nat} (h : Nat) (p q : List (Fin A) → R) : R :=
  R.ofQ (Q.invPow2 1) * strSum A h (fun y => R.abs (p y - q y))

theorem hellingerSq_le_kl {A : Nat} (h : Nat) (p q : List (Fin A) → R)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (habs : ∀ y, 0 < p y → 0 < q y)
    (hp1 : strSum A h p = 1) (hq1 : strSum A h q ≤ 1) :
    hellingerSq h p q hp hq ≤ strSum A h (fun y => klTerm (p y) (q y)) := by
  unfold hellingerSq
  -- Pointwise: (√p - √q)^2 = p + q - 2√(pq), and klTerm p q ≥ 2(p - √(pq))
  -- Summing: ∑ (√p - √q)^2 = ∑ p + ∑ q - 2∑√(pq) ≤ 2 - 2∑√(pq) = ∑ 2(p - √(pq)) ≤ ∑ klTerm p q!
  have hpt : ∀ y : List (Fin A),
      R.ofNat 2 * (p y - R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)) ≤ klTerm (p y) (q y) := by
    intro y
    by_cases hpy : 0 < p y
    · have hqy : 0 < q y := habs y hpy
      rw [klTerm_of_pos hpy hqy]
      let r := R.divPos (R.sqrt (q y) (hq y)) (R.sqrt (p y) (hp y))
        (by
          refine ⟨R.sqrt_nonneg _ _, fun hz => ?_⟩
          have hsq := R.sqrt_mul_self (p y) (hp y)
          rw [← hz, R.mul_zero] at hsq
          exact hpy.2 hsq)
      have hr_pos : 0 < r := R.divPos_pos
        (by
          refine ⟨R.sqrt_nonneg _ _, fun hz => ?_⟩
          have hsq := R.sqrt_mul_self (q y) (hq y)
          rw [← hz, R.mul_zero] at hsq
          exact hqy.2 hsq)
        (by
          refine ⟨R.sqrt_nonneg _ _, fun hz => ?_⟩
          have hsq := R.sqrt_mul_self (p y) (hp y)
          rw [← hz, R.mul_zero] at hsq
          exact hpy.2 hsq)
      have hrr : r * r = R.divPos (q y) (p y) hpy := by
        dsimp only [r]
        have hsp_pos : 0 < R.sqrt (p y) (hp y) :=
          ⟨R.sqrt_nonneg _ _, fun hz => by
            have hsq := R.sqrt_mul_self (p y) (hp y); rw [← hz, R.mul_zero] at hsq; exact hpy.2 hsq⟩
        rw [R.divPos_mul_divPos hsp_pos hsp_pos, R.sqrt_mul_self (q y) (hq y)]
        exact R.divPos_proof_irrel _ hpy (R.sqrt_mul_self (p y) (hp y))
      have hln_r : R.ln r hr_pos ≤ r - 1 := R.ln_le_sub_one hr_pos
      have h2ln : R.ofNat 2 * R.ln r hr_pos = R.ln (R.divPos (q y) (p y) hpy) (R.divPos_pos hqy hpy) := by
        have h2 : R.ofNat 2 = (1 : R) + 1 := by change R.ofNat (1 + 1) = 1 + 1; exact R.ofNat_add 1 1
        rw [h2, R.right_distrib, R.one_mul, ← R.ln_mul hr_pos hr_pos]
        exact R.ln_proof_irrel _ _ hrr
      have hinv_eq : R.divPos (q y) (p y) hpy = R.invPos (R.divPos (p y) (q y) hqy) (R.divPos_pos hpy hqy) := by
        have hprod : R.divPos (p y) (q y) hqy * R.divPos (q y) (p y) hpy = 1 :=
          R.divPos_mul_divPos_comm_eq_one hpy hqy
        have hc := congrArg (R.invPos (R.divPos (p y) (q y) hqy) (R.divPos_pos hpy hqy) * ·) hprod
        rw [← R.mul_assoc, R.mul_comm (R.invPos _ _), R.mul_invPos, R.one_mul, R.mul_one] at hc
        exact hc
      have hneg_ln : R.ofNat 2 * (1 - r) ≤ R.ln (R.divPos (p y) (q y) hqy) (R.divPos_pos hpy hqy) := by
        have h1 : R.ofNat 2 * R.ln r hr_pos ≤ R.ofNat 2 * (r - 1) :=
          R.mul_le_mul_of_nonneg_left hln_r (R.ofNat_nonneg 2)
        rw [h2ln, R.ln_proof_irrel _ (R.invPos_pos _ (R.divPos_pos hpy hqy)) hinv_eq, R.ln_invPos] at h1
        have h2 := R.neg_le_neg h1
        rw [R.neg_neg] at h2
        have hrew : -(R.ofNat 2 * (r - 1)) = R.ofNat 2 * (1 - r) := by
          rw [← R.mul_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
        rwa [hrew] at h2
      have hmul := R.mul_le_mul_of_nonneg_left hneg_ln hpy.1
      have hpr : p y * r = R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y) := by
        dsimp only [r]
        have hp_sq : p y = R.sqrt (p y) (hp y) * R.sqrt (p y) (hp y) := (R.sqrt_mul_self (p y) (hp y)).symm
        have hsp_pos : 0 < R.sqrt (p y) (hp y) :=
          ⟨R.sqrt_nonneg _ _, fun hz => by
            have hsq := R.sqrt_mul_self (p y) (hp y); rw [← hz, R.mul_zero] at hsq; exact hpy.2 hsq⟩
        have hcancel_sp : R.sqrt (p y) (hp y) * R.divPos (R.sqrt (q y) (hq y)) (R.sqrt (p y) (hp y)) hsp_pos =
                          R.sqrt (q y) (hq y) := by
          rw [R.mul_comm, R.divPos_mul_cancel]
        conv => lhs; arg 1; rw [hp_sq]
        rw [R.mul_assoc, hcancel_sp]
      have hl : p y * (R.ofNat 2 * (1 - r)) = R.ofNat 2 * (p y - R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)) := by
        rw [← R.mul_assoc, R.mul_comm (p y) (R.ofNat 2), R.mul_assoc, R.sub_eq_add_neg,
            R.left_distrib, R.mul_one, R.mul_neg, hpr, R.sub_eq_add_neg]
      rwa [hl] at hmul
    · have hp0 : p y = 0 := R.eq_zero_of_not_pos (hp y) hpy
      have hsq0 : R.sqrt (p y) (hp y) = 0 := by
        have hsq : R.sqrt (p y) (hp y) * R.sqrt (p y) (hp y) = 0 := (R.sqrt_mul_self (p y) (hp y)).trans hp0
        cases R.le_total (R.sqrt (p y) (hp y)) 0 with
        | inl hle => exact R.le_antisymm hle (R.sqrt_nonneg _ _)
        | inr hge =>
          by_cases hz : R.sqrt (p y) (hp y) = 0
          · exact hz
          · have hpos : 0 < R.sqrt (p y) (hp y) := ⟨hge, fun he => hz he.symm⟩
            exact absurd hsq.symm (R.mul_pos hpos hpos).2
      rw [hsq0, R.zero_mul]
      have h0sub : p y - 0 = 0 := by rw [hp0, R.sub_self]
      rw [h0sub, R.mul_zero, hp0, klTerm_of_zero]; exact R.le_refl 0
  have hexpand : ∀ y,
      (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) * (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) =
      (p y + q y) + -(R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) := by
    intro y
    let sp := R.sqrt (p y) (hp y)
    let sq := R.sqrt (q y) (hq y)
    have h2 : R.ofNat 2 = (1 : R) + 1 := by change R.ofNat (1 + 1) = 1 + 1; exact R.ofNat_add 1 1
    show (sp - sq) * (sp - sq) = (p y + q y) + -(R.ofNat 2 * (sp * sq))
    rw [R.sub_eq_add_neg, R.right_distrib, R.left_distrib, R.left_distrib,
        R.mul_neg, R.neg_mul, R.neg_mul, R.mul_neg, R.neg_neg, R.mul_comm sq sp,
        R.sqrt_mul_self, R.sqrt_mul_self, h2, R.right_distrib (1 : R) 1, R.one_mul, R.neg_add]
    rw [R.add_assoc (p y), ← R.add_assoc (-(sp * sq)),
        R.add_comm (-(sp * sq) + -(sp * sq)) (q y), ← R.add_assoc (p y)]
  have hsum_h2 : strSum A h (fun y => (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) *
                                      (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y))) =
                 (strSum A h p + strSum A h q) +
                 -(R.ofNat 2 * strSum A h (fun y => R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) := by
    rw [strSum_congr (fun y _ => hexpand y), strSum_add, strSum_add]
    congr 1
    have hneg : strSum A h (fun y => -(R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)))) =
                -strSum A h (fun y => R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) := by
      have h1 := strSum_mul_left (A := A) (k := h) (-1) (fun y => R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)))
      have h2 : ∀ y, (-1 : R) * (R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) =
                     -(R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) :=
        fun y => by rw [R.neg_mul, R.one_mul]
      rw [strSum_congr (fun y _ => h2 y), R.neg_mul, R.one_mul] at h1
      exact h1
    rw [hneg, strSum_mul_left]
  have hsum_2 : strSum A h (fun y => R.ofNat 2 * (p y - R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) =
                (strSum A h p + strSum A h p) +
                -(R.ofNat 2 * strSum A h (fun y => R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) := by
    have h2 : R.ofNat 2 = (1 : R) + 1 := by change R.ofNat (1 + 1) = 1 + 1; exact R.ofNat_add 1 1
    have hrew : ∀ y, R.ofNat 2 * (p y - R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)) =
                     (p y + p y) + -(R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) := by
      intro y
      rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
      conv => lhs; arg 1; rw [h2, R.right_distrib, R.one_mul]
    rw [strSum_congr (fun y _ => hrew y), strSum_add, strSum_add]
    congr 1
    have hneg : strSum A h (fun y => -(R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)))) =
                -strSum A h (fun y => R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) := by
      have h1 := strSum_mul_left (A := A) (k := h) (-1) (fun y => R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)))
      have h2' : ∀ y, (-1 : R) * (R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) =
                      -(R.ofNat 2 * (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) :=
        fun y => by rw [R.neg_mul, R.one_mul]
      rw [strSum_congr (fun y _ => h2' y), R.neg_mul, R.one_mul] at h1
      exact h1
    rw [hneg, strSum_mul_left]
  rw [hsum_h2]
  calc (strSum A h p + strSum A h q) + -(R.ofNat 2 * strSum A h (fun y => R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)))
      ≤ (strSum A h p + strSum A h p) + -(R.ofNat 2 * strSum A h (fun y => R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) := by
        apply R.add_le_add_right
        apply R.add_le_add (R.le_refl _)
        rw [hp1]; exact hq1
    _ = strSum A h (fun y => R.ofNat 2 * (p y - R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y))) := hsum_2.symm
    _ ≤ strSum A h (fun y => klTerm (p y) (q y)) := strSum_mono (fun y _ => hpt y)

theorem tvDist_sq_le_hellingerSq {A : Nat} (h : Nat) (p q : List (Fin A) → R)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : strSum A h p = 1) (hq1 : strSum A h q ≤ 1) :
    tvDist h p q * tvDist h p q ≤ hellingerSq h p q hp hq := by
  unfold tvDist hellingerSq
  -- (∑ |p - q|)^2 = (∑ |√p - √q| * (√p + √q))^2 ≤ (∑ (√p - √q)^2) * (∑ (√p + √q)^2)
  -- and ∑ (√p + √q)^2 ≤ ∑ 2(p + q) = 2(∑p + ∑q) ≤ 4!
  let a : List (Fin A) → R := fun y => R.abs (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y))
  let b : List (Fin A) → R := fun y => R.sqrt (p y) (hp y) + R.sqrt (q y) (hq y)
  have hpt : ∀ y, R.abs (p y - q y) = a y * b y := by
    intro y
    have hdiff : p y - q y = (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) * b y := by
      dsimp only [b]
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg (R.sqrt (p y) (hp y)), R.right_distrib, R.left_distrib, R.left_distrib,
          R.neg_mul, R.neg_mul, R.sqrt_mul_self, R.sqrt_mul_self,
          R.mul_comm (R.sqrt (q y) (hq y)) (R.sqrt (p y) (hp y)),
          R.add_assoc (p y), ← R.add_assoc (R.sqrt (p y) (hp y) * R.sqrt (q y) (hq y)),
          R.add_neg, R.zero_add]
    have hb_nn : 0 ≤ b y := by
      have h := R.add_le_add (R.sqrt_nonneg (p y) (hp y)) (R.sqrt_nonneg (q y) (hq y))
      rwa [R.add_zero] at h
    rw [hdiff, R.abs_mul, R.abs_eq_self hb_nn]
  have hcs := cauchy_schwarz_strSum A h a b
  have ha_sq : strSum A h (fun y => a y * a y) =
               strSum A h (fun y => (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) *
                                    (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y))) :=
    strSum_congr (fun y _ => by dsimp only [a]; rw [← R.abs_mul, R.abs_eq_self (R.sq_nonneg _)])
  have hb_sq : strSum A h (fun y => b y * b y) ≤ R.ofNat 4 := by
    have hpt_b : ∀ y, b y * b y ≤ R.ofNat 2 * (p y + q y) := by
      intro y
      have hdiff_nn : 0 ≤ (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) *
                          (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) := R.sq_nonneg _
      have hid : b y * b y + (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) *
                             (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) =
                 R.ofNat 2 * (p y + q y) := by
        let sp := R.sqrt (p y) (hp y)
        let sq := R.sqrt (q y) (hq y)
        have h2 : R.ofNat 2 = (1 : R) + 1 := by change R.ofNat (1 + 1) = 1 + 1; exact R.ofNat_add 1 1
        show (sp + sq) * (sp + sq) + (sp - sq) * (sp - sq) = R.ofNat 2 * (p y + q y)
        rw [R.sub_eq_add_neg, R.right_distrib, R.right_distrib, R.left_distrib, R.left_distrib,
            R.left_distrib, R.left_distrib, R.mul_neg, R.neg_mul, R.neg_mul, R.mul_neg, R.neg_neg,
            R.sqrt_mul_self, R.sqrt_mul_self, R.mul_comm sq sp, h2, R.right_distrib (1 : R) 1, R.one_mul]
        -- (p + sp*sq + (sp*sq + q)) + (p + -(sp*sq) + (-(sp*sq) + q)) = (p + q) + (p + q)
        let X := sp * sq
        show (p y + X + (X + q y)) + (p y + -X + (-X + q y)) = (p y + q y) + (p y + q y)
        have hL : p y + X + (X + q y) = (p y + q y) + (X + X) := by
          rw [R.add_assoc (p y) X (X + q y), ← R.add_assoc X X (q y),
              R.add_comm (X + X) (q y), ← R.add_assoc (p y)]
        have hR : p y + -X + (-X + q y) = (p y + q y) + (-X + -X) := by
          rw [R.add_assoc (p y) (-X) (-X + q y), ← R.add_assoc (-X) (-X) (q y),
              R.add_comm (-X + -X) (q y), ← R.add_assoc (p y)]
        rw [hL, hR, R.add_assoc (p y + q y) (X + X), ← R.add_assoc (X + X) (p y + q y),
            R.add_comm (X + X) (p y + q y), R.add_assoc (p y + q y) (X + X), ← R.add_assoc (p y + q y)]
        have hcancel : (X + X) + (-X + -X) = 0 := by
          rw [← R.neg_add, R.add_neg]
        rw [hcancel, R.add_zero]
      have h1 := R.add_le_add (R.le_refl (b y * b y)) hdiff_nn
      rwa [R.add_zero, hid] at h1
    calc strSum A h (fun y => b y * b y)
        ≤ strSum A h (fun y => R.ofNat 2 * (p y + q y)) := strSum_mono (fun y _ => hpt_b y)
      _ = R.ofNat 2 * (strSum A h p + strSum A h q) := by rw [strSum_mul_left, strSum_add]
      _ ≤ R.ofNat 2 * (1 + 1) := by
          apply R.mul_le_mul_of_nonneg_left _ (R.ofNat_nonneg 2)
          rw [hp1]; exact R.add_le_add (R.le_refl 1) hq1
      _ = R.ofNat 4 := by
          have h2 : (1 : R) + 1 = R.ofNat 2 := (R.ofNat_add 1 1).symm
          rw [h2, ← R.ofNat_mul]
  rw [strSum_congr (fun y _ => hpt y)]
  have hquarter : R.ofQ (Q.invPow2 1) * R.ofQ (Q.invPow2 1) * R.ofNat 4 = 1 := by
    change R.ofQ (Q.invPow2 1 * Q.invPow2 1 * Q.ofNat 4) = R.ofQ 1
    congr 1; apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat; rfl
  have hrew : (R.ofQ (Q.invPow2 1) * strSum A h (fun y => a y * b y)) *
              (R.ofQ (Q.invPow2 1) * strSum A h (fun y => a y * b y)) =
              (R.ofQ (Q.invPow2 1) * R.ofQ (Q.invPow2 1)) *
              (strSum A h (fun y => a y * b y) * strSum A h (fun y => a y * b y)) := by
    rw [R.mul_assoc (R.ofQ (Q.invPow2 1)), ← R.mul_assoc (strSum A h (fun y => a y * b y)),
        R.mul_comm (strSum A h (fun y => a y * b y)) (R.ofQ (Q.invPow2 1)),
        R.mul_assoc (R.ofQ (Q.invPow2 1)), ← R.mul_assoc (R.ofQ (Q.invPow2 1))]
  rw [hrew]
  have h14_nn : 0 ≤ R.ofQ (Q.invPow2 1) * R.ofQ (Q.invPow2 1) :=
    R.mul_nonneg (R.ofQ_le_ofQ (Q.invPow2_pos 1).1) (R.ofQ_le_ofQ (Q.invPow2_pos 1).1)
  have hH2_nn : 0 ≤ strSum A h (fun y => a y * a y) := strSum_nonneg (fun y _ => R.sq_nonneg _)
  calc (R.ofQ (Q.invPow2 1) * R.ofQ (Q.invPow2 1)) *
       (strSum A h (fun y => a y * b y) * strSum A h (fun y => a y * b y))
      ≤ (R.ofQ (Q.invPow2 1) * R.ofQ (Q.invPow2 1)) *
        (strSum A h (fun y => a y * a y) * strSum A h (fun y => b y * b y)) :=
        R.mul_le_mul_of_nonneg_left hcs h14_nn
    _ ≤ (R.ofQ (Q.invPow2 1) * R.ofQ (Q.invPow2 1)) *
        (strSum A h (fun y => a y * a y) * R.ofNat 4) :=
        R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_left hb_sq hH2_nn) h14_nn
    _ = (R.ofQ (Q.invPow2 1) * R.ofQ (Q.invPow2 1) * R.ofNat 4) * strSum A h (fun y => a y * a y) := by
        rw [R.mul_comm (strSum A h (fun y => a y * a y)) (R.ofNat 4), ← R.mul_assoc]
    _ = strSum A h (fun y => (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y)) *
                             (R.sqrt (p y) (hp y) - R.sqrt (q y) (hq y))) := by
        rw [hquarter, R.one_mul, ha_sq]

/-- Expected h-step squared Total Variation distance `E_μ[TV(μ(·|x_{<t}), ξ(·|x_{<t}))^2]`. -/
noncomputable def multiStepTVSq {A : Nat} (μ : Measure A) (ξ : Semimeasure A) (t h : Nat) : R :=
  strSum A t (fun x =>
    if hx : 0 < μ.prob x ∧ 0 < ξ.prob x then
      let tv := tvDist h (fun y => R.divPos (μ.prob (x ++ y)) (μ.prob x) hx.1)
                         (fun y => R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hx.2)
      μ.prob x * (tv * tv)
    else 0)

theorem multiStepTVSq_le_multiStepKL {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (t h : Nat) :
    multiStepTVSq μ ξ t h ≤ multiStepKL μ ξ t h := by
  unfold multiStepTVSq multiStepKL
  apply strSum_mono
  intro x _
  by_cases hx : 0 < μ.prob x ∧ 0 < ξ.prob x
  · rw [dite_eq_left hx, dite_eq_left hx]
    apply R.mul_le_mul_of_nonneg_left _ hx.1.1
    let p : List (Fin A) → R := fun y => R.divPos (μ.prob (x ++ y)) (μ.prob x) hx.1
    let q : List (Fin A) → R := fun y => R.divPos (ξ.prob (x ++ y)) (ξ.prob x) hx.2
    have hp : ∀ y, 0 ≤ p y := fun y => R.divPos_nonneg (μ.nonneg _) hx.1
    have hq : ∀ y, 0 ≤ q y := fun y => R.divPos_nonneg (ξ.nonneg _) hx.2
    have habs : ∀ y, 0 < p y → 0 < q y := fun y hpy => by
      have hμy : 0 < μ.prob (x ++ y) := by
        have h1 := R.mul_pos hpy hx.1; rwa [R.divPos_mul_cancel] at h1
      exact R.divPos_pos (hdom.xi_pos_of_mu_pos hμy) hx.2
    have hp1 : strSum A h p = 1 := by
      dsimp only [p]; unfold R.divPos; rw [strSum_mul_right, μ.strSum_eq x h, R.mul_invPos]
    have hq1 : strSum A h q ≤ 1 := by
      dsimp only [q]; unfold R.divPos; rw [strSum_mul_right]
      have h1 := R.mul_le_mul_of_nonneg_right (ξ.strSum_le x h) (R.invPos_pos _ hx.2).1
      rwa [R.mul_invPos] at h1
    exact R.le_trans (tvDist_sq_le_hellingerSq h p q hp hq hp1 hq1)
                     (hellingerSq_le_kl h p q hp hq habs hp1 hq1)
  · rw [dite_eq_right hx, dite_eq_right hx]; exact R.le_refl 0

/-- Bounded-reward value prediction error bound:
    for any payoff `V : List (Fin A) → R` with `0 ≤ V y ≤ 1`,
    `|E_p[V] - E_q[V]|^2 ≤ 4 * TV(p, q)^2 ≤ 4 * KL(p || q)`. -/
theorem value_error_sq_le_four_tvSq {A : Nat} (h : Nat) (p q V : List (Fin A) → R)
    (hV0 : ∀ y, 0 ≤ V y) (hV1 : ∀ y, V y ≤ 1) :
    (strSum A h (fun y => p y * V y) - strSum A h (fun y => q y * V y)) *
    (strSum A h (fun y => p y * V y) - strSum A h (fun y => q y * V y)) ≤
    R.ofNat 4 * (tvDist h p q * tvDist h p q) := by
  have hsub : strSum A h (fun y => p y * V y) - strSum A h (fun y => q y * V y) =
              strSum A h (fun y => (p y - q y) * V y) := by
    have hneg : strSum A h (fun y => -(q y * V y)) = -strSum A h (fun y => q y * V y) := by
      have h1 := strSum_mul_left (A := A) (k := h) (-1) (fun y => q y * V y)
      have h2 : ∀ y, (-1 : R) * (q y * V y) = -(q y * V y) := fun y => by rw [R.neg_mul, R.one_mul]
      rw [strSum_congr (fun y _ => h2 y), R.neg_mul, R.one_mul] at h1
      exact h1
    rw [R.sub_eq_add_neg, ← hneg, ← strSum_add]
    exact strSum_congr (fun y _ => by rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul])
  have habs : R.abs (strSum A h (fun y => (p y - q y) * V y)) ≤
              strSum A h (fun y => R.abs (p y - q y)) := by
    refine R.le_trans (strSum_abs_le _) (strSum_mono (fun y _ => ?_))
    rw [R.abs_mul, R.abs_eq_self (hV0 y)]
    calc R.abs (p y - q y) * V y ≤ R.abs (p y - q y) * 1 := R.mul_le_mul_of_nonneg_left (hV1 y) (R.abs_nonneg _)
      _ = R.abs (p y - q y) := R.mul_one _
  have h2tv : strSum A h (fun y => R.abs (p y - q y)) = R.ofNat 2 * tvDist h p q := by
    unfold tvDist
    rw [← R.mul_assoc]
    have h2h : R.ofNat 2 * R.ofQ (Q.invPow2 1) = 1 := by
      change R.ofQ (Q.ofNat 2 * Q.invPow2 1) = R.ofQ 1
      congr 1; apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat; rfl
    rw [h2h, R.one_mul]
  rw [hsub]
  have hsq_eq : strSum A h (fun y => (p y - q y) * V y) * strSum A h (fun y => (p y - q y) * V y) =
                R.abs (strSum A h (fun y => (p y - q y) * V y)) * R.abs (strSum A h (fun y => (p y - q y) * V y)) := by
    rw [← R.abs_mul, R.abs_eq_self (R.sq_nonneg _)]
  rw [hsq_eq]
  have hrhs_nn : 0 ≤ strSum A h (fun y => R.abs (p y - q y)) := strSum_nonneg (fun y _ => R.abs_nonneg _)
  have hsq_le : R.abs (strSum A h (fun y => (p y - q y) * V y)) * R.abs (strSum A h (fun y => (p y - q y) * V y)) ≤
                strSum A h (fun y => R.abs (p y - q y)) * strSum A h (fun y => R.abs (p y - q y)) :=
    R.le_trans (R.mul_le_mul_of_nonneg_left habs (R.abs_nonneg _))
               (R.mul_le_mul_of_nonneg_right habs hrhs_nn)
  rw [h2tv] at hsq_le
  have h4eq : (R.ofNat 2 * tvDist h p q) * (R.ofNat 2 * tvDist h p q) =
              R.ofNat 4 * (tvDist h p q * tvDist h p q) := by
    have h22 : R.ofNat 2 * R.ofNat 2 = R.ofNat 4 := (R.ofNat_mul 2 2).symm
    rw [R.mul_assoc (R.ofNat 2), ← R.mul_assoc (tvDist h p q) (R.ofNat 2),
        R.mul_comm (tvDist h p q) (R.ofNat 2), R.mul_assoc (R.ofNat 2), ← R.mul_assoc (R.ofNat 2), h22]
  rwa [h4eq] at hsq_le

/-! ## Section 5: Complete Resolution of Hutter's Open Problem 5f (CPCUH) -/

/-- Horizon-overlap count at step `s`: number of `t < T` whose lookahead window `[t, t + h t)` covers `s`. -/
def overlapCount (T : Nat) (h : Nat → Nat) (s : Nat) : Nat :=
  match T with
  | 0 => 0
  | t + 1 => overlapCount t h s + (if t ≤ s ∧ s < t + h t then 1 else 0)

/-- Upper bound on the largest step index touched by any window `[t, t + h t)` for `t < T`. -/
def horizonEnd (T : Nat) (h : Nat → Nat) : Nat :=
  match T with
  | 0 => 0
  | t + 1 => Nat.max (horizonEnd t h) (t + h t)

/-- Maximum of a `Nat`-valued function on `{0, ..., N - 1}`. -/
def natMaxPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (natMaxPrefix f n) (f n)

/-- Exact overlap multiplicity `M_T(h) = max_{s < horizonEnd T h} overlapCount T h s`. -/
def overlapMultiplicity (T : Nat) (h : Nat → Nat) : Nat :=
  natMaxPrefix (overlapCount T h) (horizonEnd T h)

theorem horizonEnd_ge {T : Nat} {h : Nat → Nat} {t : Nat} (ht : t < T) :
    t + h t ≤ horizonEnd T h := by
  induction T with
  | zero => omega
  | succ m ih =>
    unfold horizonEnd
    by_cases htm : t < m
    · exact Nat.le_trans (ih htm) (Nat.le_max_left _ _)
    · have heq : t = m := by omega
      rw [heq]; exact Nat.le_max_right _ _

theorem natMaxPrefix_ge (f : Nat → Nat) {N s : Nat} (hs : s < N) :
    f s ≤ natMaxPrefix f N := by
  induction N with
  | zero => omega
  | succ m ih =>
    unfold natMaxPrefix
    by_cases hsm : s < m
    · exact Nat.le_trans (ih hsm) (Nat.le_max_left _ _)
    · have heq : s = m := by omega
      rw [heq]; exact Nat.le_max_right _ _

theorem natMaxPrefix_exists (f : Nat → Nat) {N : Nat} (hN : 0 < N) :
    ∃ s, s < N ∧ f s = natMaxPrefix f N := by
  induction N with
  | zero => omega
  | succ m ih =>
    unfold natMaxPrefix
    cases m with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      change f 0 = max 0 (f 0)
      rw [Nat.max_eq_right (Nat.zero_le _)]
    | succ r =>
      obtain ⟨s0, hs0, heq0⟩ := ih (by omega)
      by_cases hle : natMaxPrefix f (r + 1) ≤ f (r + 1)
      · refine ⟨r + 1, by omega, ?_⟩
        exact (Nat.max_eq_right hle).symm
      · refine ⟨s0, by omega, ?_⟩
        rw [heq0]
        exact (Nat.max_eq_left (by omega)).symm

theorem overlapCount_zero_of_ge {T : Nat} {h : Nat → Nat} {s : Nat} (hs : horizonEnd T h ≤ s) :
    overlapCount T h s = 0 := by
  induction T with
  | zero => rfl
  | succ m ih =>
    unfold horizonEnd at hs
    unfold overlapCount
    have h1 : horizonEnd m h ≤ s := Nat.le_trans (Nat.le_max_left _ _) hs
    have h2 : m + h m ≤ s := Nat.le_trans (Nat.le_max_right _ _) hs
    have hnot : ¬ (m ≤ s ∧ s < m + h m) := fun hc => by omega
    rw [ih h1, ite_eq_right hnot]

theorem overlapCount_le_multiplicity (T : Nat) (h : Nat → Nat) (s : Nat) :
    overlapCount T h s ≤ overlapMultiplicity T h := by
  by_cases hs : s < horizonEnd T h
  · exact natMaxPrefix_ge (overlapCount T h) hs
  · rw [overlapCount_zero_of_ge (by omega)]; exact Nat.zero_le _

/-- Weighted horizon-overlap sum: `∑_{t < T, t ≤ s < t + h t} α t`. -/
noncomputable def weightedOverlap (T : Nat) (h : Nat → Nat) (α : Nat → R) (s : Nat) : R :=
  rSum (fun t => if t ≤ s ∧ s < t + h t then α t else 0) T

/-- Core double-sum identity: `∑_{t < T} α t * ∑_{j < h t} d (t + j) = ∑_{s < S} weightedOverlap T h α s * d s`
    for any `S ≥ horizonEnd T h`. -/
theorem weighted_window_sum_eq (T S : Nat) (h : Nat → Nat) (α d : Nat → R)
    (hS : horizonEnd T h ≤ S) :
    rSum (fun t => α t * rSum (fun j => d (t + j)) (h t)) T =
    rSum (fun s => weightedOverlap T h α s * d s) S := by
  have hinner : ∀ t : Nat, t < T →
      α t * rSum (fun j => d (t + j)) (h t) =
      rSum (fun s => (if t ≤ s ∧ s < t + h t then α t else 0) * d s) S := by
    intro t ht
    have hte : t + h t ≤ S := Nat.le_trans (horizonEnd_ge ht) hS
    have hsplit1 : rSum (fun s => (if t ≤ s ∧ s < t + h t then α t else 0) * d s) S =
                   rSum (fun s => (if t ≤ s ∧ s < t + h t then α t else 0) * d s) (t + h t) +
                   rSum (fun j => (if t ≤ (t + h t) + j ∧ (t + h t) + j < t + h t then α t else 0) * d ((t + h t) + j)) (S - (t + h t)) := by
      have heq : S = (t + h t) + (S - (t + h t)) := by omega
      conv => lhs; rw [heq]
      exact rSum_split _ (t + h t) (S - (t + h t))
    have htail0 : rSum (fun j => (if t ≤ (t + h t) + j ∧ (t + h t) + j < t + h t then α t else 0) * d ((t + h t) + j)) (S - (t + h t)) = 0 := by
      have hc : rSum (fun j => (if t ≤ (t + h t) + j ∧ (t + h t) + j < t + h t then α t else 0) * d ((t + h t) + j)) (S - (t + h t)) =
                rSum (fun _ => (0 : R)) (S - (t + h t)) :=
        rSum_congr (fun j _ => by
          have hnot : ¬ (t ≤ (t + h t) + j ∧ (t + h t) + j < t + h t) := fun hc => by omega
          rw [ite_eq_right hnot, R.zero_mul])
      rw [hc, rSum_const, R.mul_zero]
    rw [hsplit1, htail0, R.add_zero, rSum_split]
    have hhead0 : rSum (fun s => (if t ≤ s ∧ s < t + h t then α t else 0) * d s) t = 0 := by
      have hc : rSum (fun s => (if t ≤ s ∧ s < t + h t then α t else 0) * d s) t = rSum (fun _ => (0 : R)) t :=
        rSum_congr (fun s hs => by
          have hnot : ¬ (t ≤ s ∧ s < t + h t) := fun hc => by omega
          rw [ite_eq_right hnot, R.zero_mul])
      rw [hc, rSum_const, R.mul_zero]
    rw [hhead0, R.zero_add]
    have hmid : rSum (fun j => (if t ≤ t + j ∧ t + j < t + h t then α t else 0) * d (t + j)) (h t) =
                rSum (fun j => α t * d (t + j)) (h t) :=
      rSum_congr (fun j hj => by rw [ite_eq_left ⟨by omega, by omega⟩])
    rw [hmid, rSum_mul_left]
  rw [rSum_congr hinner, rSum_swap]
  exact rSum_congr (fun s _ => by unfold weightedOverlap; rw [rSum_mul_right])

theorem weightedOverlap_ones (T : Nat) (h : Nat → Nat) (s : Nat) :
    weightedOverlap T h (fun _ => 1) s = R.ofNat (overlapCount T h s) := by
  induction T with
  | zero => rfl
  | succ m ih =>
    unfold weightedOverlap at ih ⊢
    rw [rSum_succ, ih]
    change R.ofNat (overlapCount m h s) + (if m ≤ s ∧ s < m + h m then (1 : R) else 0) =
           R.ofNat (overlapCount m h s + (if m ≤ s ∧ s < m + h m then 1 else 0))
    by_cases hc : m ≤ s ∧ s < m + h m
    · rw [ite_eq_left hc, ite_eq_left hc, R.ofNat_add]; rfl
    · rw [ite_eq_right hc, ite_eq_right hc, Nat.add_zero, R.add_zero]

/-! ### Theorem 1: Exact Cumulative Multi-Step KL & TV Convergence Bounds -/

/-- **Theorem 1a (Cumulative Growing-Horizon KL Bound):**
    For any finite-alphabet measure `μ`, any dominating semimeasure `ξ` with prior weight `w ∈ (0, 1]`,
    and any horizon schedule `h : Nat → Nat`,
    `∑_{t < T} D_t(h(t)) ≤ M_T(h) * ln(1 / w)`. -/
theorem hutter5f_cumulative_kl_bound {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (h : Nat → Nat) (T : Nat) :
    rSum (fun t => multiStepKL μ ξ t (h t)) T ≤
    R.ofNat (overlapMultiplicity T h) * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
  let S := horizonEnd T h
  have h1 : rSum (fun t => multiStepKL μ ξ t (h t)) T =
            rSum (fun t => (1 : R) * rSum (fun j => stepKL μ ξ (t + j)) (h t)) T :=
    rSum_congr (fun t _ => by rw [R.one_mul, multiStepKL_eq_sum_stepKL μ ξ hdom t (h t)])
  rw [h1, weighted_window_sum_eq T S h (fun _ => 1) (stepKL μ ξ) (Nat.le_refl S)]
  have hle : rSum (fun s => weightedOverlap T h (fun _ => 1) s * stepKL μ ξ s) S ≤
             rSum (fun s => R.ofNat (overlapMultiplicity T h) * stepKL μ ξ s) S := by
    apply rSum_mono
    intro s _
    rw [weightedOverlap_ones]
    exact R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat (overlapCount_le_multiplicity T h s))
                                       (stepKL_nonneg μ ξ hdom s)
  calc rSum (fun s => weightedOverlap T h (fun _ => 1) s * stepKL μ ξ s) S
      ≤ rSum (fun s => R.ofNat (overlapMultiplicity T h) * stepKL μ ξ s) S := hle
    _ = R.ofNat (overlapMultiplicity T h) * rSum (stepKL μ ξ) S := rSum_mul_left _ _ S
    _ ≤ R.ofNat (overlapMultiplicity T h) * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) :=
        R.mul_le_mul_of_nonneg_left (sum_stepKL_le_ln_inv μ ξ hdom S) (R.ofNat_nonneg _)

/-- **Theorem 1b (Cumulative Growing-Horizon Squared Total Variation Bound):**
    `∑_{t < T} E_μ[TV(μ(·|x_{<t}), ξ(·|x_{<t}))^2] ≤ M_T(h) * ln(1 / w)`. -/
theorem hutter5f_cumulative_tvSq_bound {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (h : Nat → Nat) (T : Nat) :
    rSum (fun t => multiStepTVSq μ ξ t (h t)) T ≤
    R.ofNat (overlapMultiplicity T h) * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) :=
  R.le_trans (rSum_mono (fun t _ => multiStepTVSq_le_multiStepKL μ ξ hdom t (h t)))
             (hutter5f_cumulative_kl_bound μ ξ hdom h T)

/-! ### Theorem 2: Universal `1/h(t)`-Weighted Summability for EVERY Nondecreasing Horizon -/

/-- Combinatorial key lemma: for ANY nondecreasing `h` with `h t ≥ 1`,
    `∑_{t < T, t ≤ s < t + h t} 1 / h(t) ≤ 1` for EVERY step `s`! -/
theorem weighted_overlap_inv_le_one (T : Nat) (h : Nat → Nat)
    (hpos : ∀ t, 1 ≤ h t) (hmono : ∀ t1 t2, t1 ≤ t2 → h t1 ≤ h t2) (s : Nat) :
    weightedOverlap T h (fun t => R.invPos (R.ofNat (h t)) (R.ofNat_pos (hpos t))) s ≤ 1 := by
  unfold weightedOverlap
  by_cases hex : ∃ t, t < T ∧ t ≤ s ∧ s < t + h t
  · -- Find the smallest t0 < T with t0 ≤ s < t0 + h t0
    have hmin : ∃ t0, t0 < T ∧ t0 ≤ s ∧ s < t0 + h t0 ∧
                      ∀ t, t < t0 → ¬ (t ≤ s ∧ s < t + h t) := by
      have hfind : ∀ n, (∃ t, t < n ∧ t ≤ s ∧ s < t + h t) →
          ∃ t0, t0 < n ∧ t0 ≤ s ∧ s < t0 + h t0 ∧ ∀ t, t < t0 → ¬ (t ≤ s ∧ s < t + h t) := by
        intro n
        induction n with
        | zero => intro ⟨t, ht, _⟩; omega
        | succ m ih =>
          intro ⟨t, ht, h1, h2⟩
          by_cases hlt : ∃ t', t' < m ∧ t' ≤ s ∧ s < t' + h t'
          · obtain ⟨t0, ht0, ha, hb, hleast⟩ := ih hlt
            exact ⟨t0, by omega, ha, hb, hleast⟩
          · have htm : t = m := by
              by_cases hcm : t < m
              · exact absurd ⟨t, hcm, h1, h2⟩ hlt
              · omega
            rw [htm] at h1 h2
            exact ⟨m, by omega, h1, h2, fun t' ht' hc => hlt ⟨t', ht', hc.1, hc.2⟩⟩
      exact hfind T hex
    obtain ⟨t0, ht0_T, ht0_le, ht0_cov, hleast⟩ := hmin
    let inv0 := R.invPos (R.ofNat (h t0)) (R.ofNat_pos (hpos t0))
    have hpt : ∀ t, t < T →
        (if t ≤ s ∧ s < t + h t then R.invPos (R.ofNat (h t)) (R.ofNat_pos (hpos t)) else 0) ≤
        (if t0 ≤ t ∧ t ≤ s then inv0 else 0) := by
      intro t _
      by_cases hc : t ≤ s ∧ s < t + h t
      · rw [ite_eq_left hc]
        have hge : t0 ≤ t := by
          apply Classical.byContradiction; intro hlt
          exact hleast t (by omega) hc
        rw [ite_eq_left ⟨hge, hc.1⟩]
        exact R.invPos_le_invPos (R.ofNat_pos (hpos t0)) (R.ofNat_pos (hpos t))
                                 (R.ofNat_le_ofNat (hmono t0 t hge))
      · rw [ite_eq_right hc]
        by_cases hc2 : t0 ≤ t ∧ t ≤ s
        · rw [ite_eq_left hc2]; exact (R.invPos_pos _ _).1
        · rw [ite_eq_right hc2]; exact R.le_refl 0
    have hcount_le : rSum (fun t => if t0 ≤ t ∧ t ≤ s then inv0 else 0) T ≤
                     R.ofNat (s + 1 - t0) * inv0 := by
      have hcnt : ∀ n : Nat,
          rSum (fun t => if t0 ≤ t ∧ t ≤ s then inv0 else 0) n ≤
          R.ofNat (min n (s + 1) - t0) * inv0 := by
        intro n
        induction n with
        | zero =>
          rw [rSum_zero]
          have h0 : min 0 (s + 1) - t0 = 0 := by omega
          rw [h0]; change (0 : R) ≤ (0 : R) * inv0; rw [R.zero_mul]; exact R.le_refl 0
        | succ m ihm =>
          rw [rSum_succ]
          by_cases hc : t0 ≤ m ∧ m ≤ s
          · rw [ite_eq_left hc]
            have hstep : min (m + 1) (s + 1) - t0 = (min m (s + 1) - t0) + 1 := by omega
            rw [hstep, R.ofNat_add, R.right_distrib]
            change rSum _ m + inv0 ≤ R.ofNat (min m (s + 1) - t0) * inv0 + (1 : R) * inv0
            rw [R.one_mul]
            exact R.add_le_add ihm (R.le_refl inv0)
          · rw [ite_eq_right hc, R.add_zero]
            have hle_n : min m (s + 1) - t0 ≤ min (m + 1) (s + 1) - t0 := by omega
            exact R.le_trans ihm (R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat hle_n) (R.invPos_pos _ _).1)
      have h1 := hcnt T
      have h2 : min T (s + 1) - t0 ≤ s + 1 - t0 := by omega
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat h2) (R.invPos_pos _ _).1)
    have hlen_le : s + 1 - t0 ≤ h t0 := by omega
    calc rSum (fun t => if t ≤ s ∧ s < t + h t then R.invPos (R.ofNat (h t)) (R.ofNat_pos (hpos t)) else 0) T
        ≤ rSum (fun t => if t0 ≤ t ∧ t ≤ s then inv0 else 0) T := rSum_mono hpt
      _ ≤ R.ofNat (s + 1 - t0) * inv0 := hcount_le
      _ ≤ R.ofNat (h t0) * inv0 := R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat hlen_le) (R.invPos_pos _ _).1
      _ = 1 := R.mul_invPos (R.ofNat (h t0)) (R.ofNat_pos (hpos t0))
  · have hzero : rSum (fun t => if t ≤ s ∧ s < t + h t then R.invPos (R.ofNat (h t)) (R.ofNat_pos (hpos t)) else 0) T = 0 := by
      have hc : rSum (fun t => if t ≤ s ∧ s < t + h t then R.invPos (R.ofNat (h t)) (R.ofNat_pos (hpos t)) else 0) T =
                rSum (fun _ => (0 : R)) T :=
        rSum_congr (fun t ht => by
          have hnot : ¬ (t ≤ s ∧ s < t + h t) := fun hc => hex ⟨t, ht, hc.1, hc.2⟩
          rw [ite_eq_right hnot])
      rw [hc, rSum_const, R.mul_zero]
    rw [hzero]; exact R.zero_lt_one.1

/-- **Theorem 2 (Universal `1/h(t)`-Weighted Summability for EVERY Nondecreasing Horizon):**
    For ANY nondecreasing horizon schedule `h : Nat → Nat` (`h t ≥ 1`), ANY `μ : Measure A`,
    ANY dominating semimeasure `ξ` with weight `w`, and ANY `T : Nat`:
    `∑_{t < T} D_t(h(t)) / h(t) ≤ ln(1 / w)`. -/
theorem hutter5f_weighted_summability_nondecreasing {A : Nat} (μ : Measure A) (ξ : Semimeasure A)
    {w : R} (hdom : Dominates ξ μ w) (h : Nat → Nat)
    (hpos : ∀ t, 1 ≤ h t) (hmono : ∀ t1 t2, t1 ≤ t2 → h t1 ≤ h t2) (T : Nat) :
    rSum (fun t => R.divPos (multiStepKL μ ξ t (h t)) (R.ofNat (h t)) (R.ofNat_pos (hpos t))) T ≤
    R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
  let S := horizonEnd T h
  let α : Nat → R := fun t => R.invPos (R.ofNat (h t)) (R.ofNat_pos (hpos t))
  have hrew : rSum (fun t => R.divPos (multiStepKL μ ξ t (h t)) (R.ofNat (h t)) (R.ofNat_pos (hpos t))) T =
              rSum (fun t => α t * rSum (fun j => stepKL μ ξ (t + j)) (h t)) T :=
    rSum_congr (fun t _ => by
      rw [multiStepKL_eq_sum_stepKL μ ξ hdom t (h t)]
      unfold R.divPos; rw [R.mul_comm])
  rw [hrew, weighted_window_sum_eq T S h α (stepKL μ ξ) (Nat.le_refl S)]
  calc rSum (fun s => weightedOverlap T h α s * stepKL μ ξ s) S
      ≤ rSum (fun s => (1 : R) * stepKL μ ξ s) S :=
        rSum_mono (fun s _ => R.mul_le_mul_of_nonneg_right
          (weighted_overlap_inv_le_one T h hpos hmono s) (stepKL_nonneg μ ξ hdom s))
    _ = rSum (stepKL μ ξ) S := rSum_congr (fun s _ => R.one_mul _)
    _ ≤ R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := sum_stepKL_le_ln_inv μ ξ hdom S

/-! ### Theorem 3: Upper/Lower Multiplicity Bounds, Cesàro Rate, and Mistake-Count Bound -/

theorem overlapCount_le_T (T : Nat) (h : Nat → Nat) (s : Nat) : overlapCount T h s ≤ T := by
  induction T with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    unfold overlapCount
    by_cases hc : m ≤ s ∧ s < m + h m
    · rw [ite_eq_left hc]; omega
    · rw [ite_eq_right hc]; omega

theorem overlapMultiplicity_upper_nondecreasing (T : Nat) (hT : 1 ≤ T) (h : Nat → Nat)
    (hmono : ∀ t1 t2, t1 ≤ t2 → h t1 ≤ h t2) :
    overlapMultiplicity T h ≤ min T (h (T - 1)) := by
  have hall : ∀ s, overlapCount T h s ≤ min T (h (T - 1)) := by
    intro s
    have hleT : overlapCount T h s ≤ T := overlapCount_le_T T h s
    have hleH : overlapCount T h s ≤ h (T - 1) := by
      have hcnt : ∀ n, n ≤ T → overlapCount n h s ≤ min n (s + 1) - (s + 1 - h (T - 1)) := by
        intro n hn
        induction n with
        | zero => unfold overlapCount; omega
        | succ m ihm =>
          unfold overlapCount
          by_cases hc : m ≤ s ∧ s < m + h m
          · rw [ite_eq_left hc]
            have hhm : h m ≤ h (T - 1) := hmono m (T - 1) (by omega)
            have hih := ihm (by omega)
            omega
          · rw [ite_eq_right hc]
            have hih := ihm (by omega)
            omega
      have h1 := hcnt T (Nat.le_refl T)
      omega
    exact Nat.le_min.mpr ⟨hleT, hleH⟩
  unfold overlapMultiplicity
  have hmax_le : ∀ N, (∀ s, s < N → overlapCount T h s ≤ min T (h (T - 1))) →
      natMaxPrefix (overlapCount T h) N ≤ min T (h (T - 1)) := by
    intro N hN
    induction N with
    | zero => exact Nat.zero_le _
    | succ m ihm =>
      unfold natMaxPrefix
      exact Nat.max_le.mpr ⟨ihm (fun s hs => hN s (Nat.lt_succ_of_lt hs)), hN m (Nat.lt_succ_self m)⟩
  exact hmax_le (horizonEnd T h) (fun s _ => hall s)

/-- **Theorem 3a (Cesàro Convergence Rate for Nondecreasing Horizon):**
    `(1 / T) * ∑_{t < T} D_t(h(t)) ≤ (h(T - 1) / T) * ln(1 / w)`. -/
theorem hutter5f_cesaro_rate {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (h : Nat → Nat)
    (hmono : ∀ t1 t2, t1 ≤ t2 → h t1 ≤ h t2) (T : Nat) (hT : 1 ≤ T) :
    R.divPos (rSum (fun t => multiStepKL μ ξ t (h t)) T) (R.ofNat T) (R.ofNat_pos hT) ≤
    R.divPos (R.ofNat (h (T - 1))) (R.ofNat T) (R.ofNat_pos hT) *
      R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
  have hln_nn : 0 ≤ R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
    apply R.ln_nonneg_of_one_le (R.invPos_pos w hdom.w_pos)
    have h1 := R.invPos_le_invPos hdom.w_pos R.zero_lt_one hdom.w_le_one
    have hinv1 : R.invPos 1 R.zero_lt_one = 1 := by have := R.mul_invPos 1 R.zero_lt_one; rwa [R.one_mul] at this
    rwa [hinv1] at h1
  have hcum := hutter5f_cumulative_kl_bound μ ξ hdom h T
  have hm_le : overlapMultiplicity T h ≤ h (T - 1) :=
    Nat.le_trans (overlapMultiplicity_upper_nondecreasing T hT h hmono) (Nat.min_le_right _ _)
  have hcum2 : rSum (fun t => multiStepKL μ ξ t (h t)) T ≤
               R.ofNat (h (T - 1)) * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) :=
    R.le_trans hcum (R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat hm_le) hln_nn)
  have hdiv := R.divPos_le_divPos_of_le hcum2 (R.ofNat_pos hT)
  have hrhs : R.divPos (R.ofNat (h (T - 1)) * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos))
                       (R.ofNat T) (R.ofNat_pos hT) =
              R.divPos (R.ofNat (h (T - 1))) (R.ofNat T) (R.ofNat_pos hT) *
                R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
    unfold R.divPos
    rw [R.mul_assoc (R.ofNat (h (T - 1))), R.mul_comm (R.ln _ _) (R.invPos (R.ofNat T) _),
        ← R.mul_assoc (R.ofNat (h (T - 1)))]
  rwa [hrhs] at hdiv

/-- Number of steps `t < T` where `f t ≥ ε`. -/
noncomputable def badStepCount (T : Nat) (f : Nat → R) (ε : R) : Nat :=
  match T with
  | 0 => 0
  | t + 1 => badStepCount t f ε + (if ε ≤ f t then 1 else 0)

/-- **Theorem 3b (Finite-Time ε-Mistake Count Bound):**
    `|{t < T : D_t(h(t)) ≥ ε}| * ε ≤ M_T(h) * ln(1 / w)`. -/
theorem hutter5f_mistake_count_bound {A : Nat} (μ : Measure A) (ξ : Semimeasure A) {w : R}
    (hdom : Dominates ξ μ w) (h : Nat → Nat) (T : Nat) (ε : R) (_hε : 0 ≤ ε) :
    R.ofNat (badStepCount T (fun t => multiStepKL μ ξ t (h t)) ε) * ε ≤
    R.ofNat (overlapMultiplicity T h) * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) := by
  have hmarkov : ∀ n, R.ofNat (badStepCount n (fun t => multiStepKL μ ξ t (h t)) ε) * ε ≤
                      rSum (fun t => multiStepKL μ ξ t (h t)) n := by
    intro n
    induction n with
    | zero =>
      rw [rSum_zero]; change (0 : R) * ε ≤ 0; rw [R.zero_mul]; exact R.le_refl 0
    | succ m ihm =>
      unfold badStepCount; rw [rSum_succ]
      by_cases hc : ε ≤ multiStepKL μ ξ m (h m)
      · rw [ite_eq_left hc, R.ofNat_add, R.right_distrib]
        change R.ofNat (badStepCount m _ ε) * ε + (1 : R) * ε ≤ _
        rw [R.one_mul]
        exact R.add_le_add ihm hc
      · rw [ite_eq_right hc, Nat.add_zero]
        have hnn : 0 ≤ multiStepKL μ ξ m (h m) := by
          rw [multiStepKL_eq_sum_stepKL μ ξ hdom m (h m)]
          exact rSum_nonneg (fun j _ => stepKL_nonneg μ ξ hdom (m + j))
        have h1 := R.add_le_add ihm hnn
        rwa [R.add_zero] at h1
  exact R.le_trans (hmarkov T) (hutter5f_cumulative_kl_bound μ ξ hdom h T)

/-! ### Theorem 4: Exact Minimax Tightness (Attainment with Constant 1!) -/

/-- Deterministic binary measure outputting `0` at every step. -/
private def detZeroProb : List (Fin 2) → R
  | [] => 1
  | b :: rest => if b.val = 0 then detZeroProb rest else 0

private theorem detZeroProb_append (x : List (Fin 2)) (b : Fin 2) :
    detZeroProb (x ++ [b]) = if b.val = 0 then detZeroProb x else 0 := by
  induction x with
  | nil =>
    change detZeroProb [b] = if b.val = 0 then 1 else 0
    unfold detZeroProb; rfl
  | cons hd tl ih =>
    change (if hd.val = 0 then detZeroProb (tl ++ [b]) else 0) =
           if b.val = 0 then (if hd.val = 0 then detZeroProb tl else 0) else 0
    rw [ih]
    by_cases h1 : hd.val = 0 <;> by_cases h2 : b.val = 0 <;> simp [h1, h2]

private def detZeroMeasure : Measure 2 where
  prob := detZeroProb
  nonneg := fun x => by
    induction x with
    | nil => exact R.zero_lt_one.1
    | cons hd tl ih => unfold detZeroProb; split; exact ih; exact R.le_refl 0
  empty_one := rfl
  sum_next := fun x => by
    unfold finSum
    change ((0 : R) + (if h : 0 < 2 then detZeroProb (x ++ [⟨0, h⟩]) else 0)) +
           (if h : 1 < 2 then detZeroProb (x ++ [⟨1, h⟩]) else 0) = detZeroProb x
    rw [R.zero_add, dite_eq_left (by omega : 0 < 2), dite_eq_left (by omega : 1 < 2),
        detZeroProb_append, detZeroProb_append]
    simp [R.add_zero]

/-- Deterministic binary measure outputting `0` before step `s*`, `1` at step `s*`, and `0` thereafter. -/
private def detFlipProbAux (sStar pos : Nat) : List (Fin 2) → R
  | [] => 1
  | b :: rest =>
    if b.val = (if pos = sStar then 1 else 0) then detFlipProbAux sStar (pos + 1) rest else 0

private def detFlipProb (sStar : Nat) (x : List (Fin 2)) : R := detFlipProbAux sStar 0 x

private theorem detFlipProbAux_append (sStar pos : Nat) (x : List (Fin 2)) (b : Fin 2) :
    detFlipProbAux sStar pos (x ++ [b]) =
    if b.val = (if pos + x.length = sStar then 1 else 0) then detFlipProbAux sStar pos x else 0 := by
  induction x generalizing pos with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    unfold detFlipProbAux; rfl
  | cons hd tl ih =>
    simp only [List.cons_append, List.length_cons]
    unfold detFlipProbAux
    have heq : pos + 1 + tl.length = pos + (tl.length + 1) := by omega
    rw [ih (pos + 1), heq]
    by_cases h1 : hd.val = (if pos = sStar then 1 else 0) <;>
    by_cases h2 : b.val = (if pos + (tl.length + 1) = sStar then 1 else 0) <;>
    simp [h1, h2]

private def detFlipMeasure (sStar : Nat) : Measure 2 where
  prob := detFlipProb sStar
  nonneg := fun x => by
    unfold detFlipProb
    have haux : ∀ p (y : List (Fin 2)), 0 ≤ detFlipProbAux sStar p y := by
      intro p y
      induction y generalizing p with
      | nil => exact R.zero_lt_one.1
      | cons hd tl ih =>
        unfold detFlipProbAux
        by_cases hc : hd.val = (if p = sStar then 1 else 0)
        · rw [ite_eq_left hc]; exact ih (p + 1)
        · rw [ite_eq_right hc]; exact R.le_refl 0
    exact haux 0 x
  empty_one := rfl
  sum_next := fun x => by
    unfold detFlipProb finSum
    change ((0 : R) + (if h : 0 < 2 then detFlipProbAux sStar 0 (x ++ [⟨0, h⟩]) else 0)) +
           (if h : 1 < 2 then detFlipProbAux sStar 0 (x ++ [⟨1, h⟩]) else 0) = detFlipProbAux sStar 0 x
    rw [R.zero_add, dite_eq_left (by omega : 0 < 2), dite_eq_left (by omega : 1 < 2),
        detFlipProbAux_append, detFlipProbAux_append, Nat.zero_add]
    by_cases hs : x.length = sStar
    · rw [ite_eq_left hs]
      change (if (0 : Nat) = 1 then detFlipProbAux sStar 0 x else 0) +
             (if (1 : Nat) = 1 then detFlipProbAux sStar 0 x else 0) = detFlipProbAux sStar 0 x
      rw [ite_eq_right (by omega), ite_eq_left rfl, R.zero_add]
    · rw [ite_eq_right hs]
      change (if (0 : Nat) = 0 then detFlipProbAux sStar 0 x else 0) +
             (if (1 : Nat) = 0 then detFlipProbAux sStar 0 x else 0) = detFlipProbAux sStar 0 x
      rw [ite_eq_left rfl, ite_eq_right (by omega), R.add_zero]

private def zerosList : Nat → List (Fin 2)
  | 0 => []
  | n + 1 => zerosList n ++ [⟨0, by omega⟩]

private theorem zerosList_length (n : Nat) : (zerosList n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => unfold zerosList; rw [List.length_append, ih]; rfl

private theorem zerosList_cons (n : Nat) : zerosList (n + 1) = ⟨0, by omega⟩ :: zerosList n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change zerosList (m + 1) ++ [⟨0, by omega⟩] = ⟨0, by omega⟩ :: (zerosList m ++ [⟨0, by omega⟩])
    rw [ih]; rfl

private theorem detZeroProb_zeros (n : Nat) : detZeroProb (zerosList n) = 1 := by
  induction n with
  | zero => rfl
  | succ m ih => unfold zerosList; rw [detZeroProb_append]; simp [ih]

private theorem detZeroProb_eq_zero_of_ne_zeros {n : Nat} {x : List (Fin 2)}
    (hlen : x.length = n) (hne : x ≠ zerosList n) : detZeroProb x = 0 := by
  induction n generalizing x with
  | zero =>
    cases x with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases x with
    | nil => simp at hlen
    | cons hd tl =>
      unfold detZeroProb
      by_cases hb : hd.val = 0
      · rw [ite_eq_left hb]
        have hlen_tl : tl.length = m := by simp at hlen; omega
        have hne_tl : tl ≠ zerosList m := by
          intro heq; apply hne
          rw [zerosList_cons, heq]; congr 1; exact Fin.ext hb
        exact ih hlen_tl hne_tl
      · rw [ite_eq_right hb]

private theorem detFlipProb_zeros (sStar n : Nat) :
    detFlipProb sStar (zerosList n) = if n ≤ sStar then 1 else 0 := by
  unfold detFlipProb
  induction n with
  | zero => simp [zerosList, detFlipProbAux]
  | succ m ih =>
    unfold zerosList
    rw [detFlipProbAux_append, ih, zerosList_length, Nat.zero_add]
    by_cases hm : m < sStar
    · rw [ite_eq_right (by omega : m ≠ sStar), ite_eq_left rfl,
          ite_eq_left (by omega : m ≤ sStar), ite_eq_left (by omega : m + 1 ≤ sStar)]
    · by_cases heq : m = sStar
      · rw [ite_eq_left heq, ite_eq_right (by omega : ¬ (0 = 1)),
            ite_eq_right (by omega : ¬ (m + 1 ≤ sStar))]
      · rw [ite_eq_right (by omega : m ≠ sStar), ite_eq_left rfl,
            ite_eq_right (by omega : ¬ (m ≤ sStar)), ite_eq_right (by omega : ¬ (m + 1 ≤ sStar))]

private theorem strSum_dirac_zeros (n : Nat) (f : List (Fin 2) → R)
    (h0 : ∀ x : List (Fin 2), x.length = n → x ≠ zerosList n → f x = 0) :
    strSum 2 n f = f (zerosList n) := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    unfold strSum
    rw [ih (fun x => finSum (fun a : Fin 2 => f (x ++ [a]))) (fun x hx hne => by
      unfold finSum
      change ((0 : R) + (if h : 0 < 2 then f (x ++ [⟨0, h⟩]) else 0)) +
             (if h : 1 < 2 then f (x ++ [⟨1, h⟩]) else 0) = 0
      rw [R.zero_add, dite_eq_left (by omega : 0 < 2), dite_eq_left (by omega : 1 < 2)]
      have h1 : x ++ [⟨0, by omega⟩] ≠ zerosList (m + 1) := by
        intro heq; apply hne
        unfold zerosList at heq
        exact (List.append_inj heq (by rw [hx, zerosList_length])).1
      have h2 : x ++ [⟨1, by omega⟩] ≠ zerosList (m + 1) := by
        intro heq; unfold zerosList at heq
        have hlast := (List.append_inj heq (by rw [hx, zerosList_length])).2
        have hval := congrArg (fun l => l.head?) hlast
        simp at hval
      rw [h0 _ (by simp [hx]) h1, h0 _ (by simp [hx]) h2, R.add_zero])]
    unfold finSum
    change ((0 : R) + (if h : 0 < 2 then f (zerosList m ++ [⟨0, h⟩]) else 0)) +
           (if h : 1 < 2 then f (zerosList m ++ [⟨1, h⟩]) else 0) = f (zerosList (m + 1))
    rw [R.zero_add, dite_eq_left (by omega : 0 < 2), dite_eq_left (by omega : 1 < 2)]
    have hne1 : zerosList m ++ [⟨1, by omega⟩] ≠ zerosList (m + 1) := by
      intro heq
      have heq' : zerosList m ++ [⟨1, by omega⟩] = zerosList m ++ [⟨0, by omega⟩] := heq
      have hlast := (List.append_inj heq' rfl).2
      have hval := congrArg (fun l => l.head?) hlast
      simp at hval
    rw [h0 _ (by simp [zerosList_length]) hne1, R.add_zero]
    rfl

/-- **Theorem 4 (Exact Minimax Tightness of Hutter's Growing-Horizon Bound):**
    For ANY horizon schedule `h` (`∀ t, 1 ≤ h t`), ANY `T ≥ 1`, and ANY prior weight `w ∈ (0, 1)`,
    there exist concrete binary measures `μ : Measure 2` and a 2-environment Bayesian mixture
    `ξ : Semimeasure 2` with `Dominates ξ μ w` attaining the cumulative KL upper bound **EXACTLY**:
    `∑_{t < T} D_t(h(t)) = M_T(h) * ln(1 / w)`. -/
theorem hutter5f_exact_minimax_tightness (h : Nat → Nat) (hpos : ∀ t, 1 ≤ h t)
    (T : Nat) (hT : 1 ≤ T) (w : R) (hw_pos : 0 < w) (hw_lt : w < 1) :
    ∃ (μ : Measure 2) (ξ : Semimeasure 2) (_hdom : Dominates ξ μ w),
      rSum (fun t => multiStepKL μ ξ t (h t)) T =
      R.ofNat (overlapMultiplicity T h) * R.ln (R.invPos w hw_pos) (R.invPos_pos w hw_pos) := by
  have hS_pos : 0 < horizonEnd T h := by
    have h1 := horizonEnd_ge (T := T) (h := h) (t := 0) (by omega)
    have h2 := hpos 0; omega
  obtain ⟨sStar, hsStar_lt, hsStar_eq⟩ := natMaxPrefix_exists (overlapCount T h) hS_pos
  have hw2_nn : 0 ≤ 1 - w := R.sub_nonneg_iff.mpr hw_lt.1
  have hsum1 : w + (1 - w) ≤ 1 := by
    rw [R.sub_eq_add_neg, R.add_comm 1 (-w), ← R.add_assoc, R.add_neg, R.zero_add]; exact R.le_refl 1
  let μ := detZeroMeasure
  let ν := detFlipMeasure sStar
  let ξ := mixSemimeasure w (1 - w) hw_pos.1 hw2_nn hsum1 μ.toSemimeasure ν.toSemimeasure
  have hdom : Dominates ξ μ w := mixSemimeasure_dominates_left hw_pos hw2_nn hsum1 μ ν.toSemimeasure
  refine ⟨μ, ξ, hdom, ?_⟩
  -- Compute stepKL μ ξ s exactly for every s!
  have hstep_exact : ∀ s : Nat,
      stepKL μ ξ s = if s = sStar then R.ln (R.invPos w hw_pos) (R.invPos_pos w hw_pos) else 0 := by
    intro s
    unfold stepKL
    rw [strSum_dirac_zeros s _ (fun x hx hne => by
      have hμ0 : μ.prob x = 0 := detZeroProb_eq_zero_of_ne_zeros hx hne
      have hnot : ¬ (0 < μ.prob x ∧ 0 < ξ.prob x) := fun hc => by rw [hμ0] at hc; exact hc.1.2 rfl
      rw [dite_eq_right hnot])]
    have hμz : μ.prob (zerosList s) = 1 := detZeroProb_zeros s
    have hμz_pos : 0 < μ.prob (zerosList s) := hμz ▸ R.zero_lt_one
    have hξz_pos : 0 < ξ.prob (zerosList s) := hdom.xi_pos_of_mu_pos hμz_pos
    rw [dite_eq_left ⟨hμz_pos, hξz_pos⟩]
    have hμz_mul : ∀ v : R, μ.prob (zerosList s) * v = v := fun v => by rw [hμz, R.one_mul]
    rw [hμz_mul]
    unfold finSum
    change ((0 : R) + (if h0 : 0 < 2 then
              klTerm (R.divPos (μ.prob (zerosList s ++ [⟨0, h0⟩])) (μ.prob (zerosList s)) hμz_pos)
                     (R.divPos (ξ.prob (zerosList s ++ [⟨0, h0⟩])) (ξ.prob (zerosList s)) hξz_pos) else 0)) +
           (if h1 : 1 < 2 then
              klTerm (R.divPos (μ.prob (zerosList s ++ [⟨1, h1⟩])) (μ.prob (zerosList s)) hμz_pos)
                     (R.divPos (ξ.prob (zerosList s ++ [⟨1, h1⟩])) (ξ.prob (zerosList s)) hξz_pos) else 0) = _
    rw [R.zero_add, dite_eq_left (by omega : 0 < 2), dite_eq_left (by omega : 1 < 2)]
    have hμ1_zero : μ.prob (zerosList s ++ [⟨1, by omega⟩]) = 0 := by
      change detZeroProb (zerosList s ++ [⟨1, by omega⟩]) = 0
      rw [detZeroProb_append]; simp
    have hdiv1_zero : R.divPos (μ.prob (zerosList s ++ [⟨1, by omega⟩])) (μ.prob (zerosList s)) hμz_pos = 0 := by
      rw [hμ1_zero]; unfold R.divPos; rw [R.zero_mul]
    rw [hdiv1_zero, klTerm_of_zero, R.add_zero]
    have hμ0_one : μ.prob (zerosList s ++ [⟨0, by omega⟩]) = 1 := detZeroProb_zeros (s + 1)
    have hp0_one : R.divPos (μ.prob (zerosList s ++ [⟨0, by omega⟩])) (μ.prob (zerosList s)) hμz_pos = 1 := by
      rw [hμ0_one, R.divPos_proof_irrel hμz_pos R.zero_lt_one hμz, R.divPos_self]
    have hξ_zeros : ∀ n, ξ.prob (zerosList n) = if n ≤ sStar then 1 else w := by
      intro n
      change w * detZeroProb (zerosList n) + (1 - w) * detFlipProb sStar (zerosList n) = _
      rw [detZeroProb_zeros n, detFlipProb_zeros sStar n, R.mul_one]
      by_cases hn : n ≤ sStar
      · rw [ite_eq_left hn, ite_eq_left hn, R.mul_one, R.sub_eq_add_neg, R.add_comm 1 (-w), ← R.add_assoc, R.add_neg, R.zero_add]
      · rw [ite_eq_right hn, ite_eq_right hn, R.mul_zero, R.add_zero]
    have hξ_next : ξ.prob (zerosList s ++ [⟨0, by omega⟩]) = if s + 1 ≤ sStar then 1 else w := hξ_zeros (s + 1)
    have hξ_curr : ξ.prob (zerosList s) = if s ≤ sStar then 1 else w := hξ_zeros s
    by_cases hseq : s = sStar
    · rw [ite_eq_left hseq]
      have hq_eq : R.divPos (ξ.prob (zerosList s ++ [⟨0, by omega⟩])) (ξ.prob (zerosList s)) hξz_pos = w := by
        have hc1 : ξ.prob (zerosList s ++ [⟨0, by omega⟩]) = w := by rw [hξ_next, ite_eq_right (by omega)]
        have hc2 : ξ.prob (zerosList s) = 1 := by rw [hξ_curr, ite_eq_left (by omega)]
        rw [hc1, R.divPos_proof_irrel hξz_pos R.zero_lt_one hc2]
        unfold R.divPos
        have hinv1 : R.invPos 1 R.zero_lt_one = 1 := by have := R.mul_invPos 1 R.zero_lt_one; rwa [R.one_mul] at this
        rw [hinv1, R.mul_one]
      rw [hp0_one, hq_eq, klTerm_of_pos R.zero_lt_one hw_pos, R.one_mul]
      apply R.ln_proof_irrel
      unfold R.divPos; rw [R.one_mul]
    · rw [ite_eq_right hseq]
      have hq_one : R.divPos (ξ.prob (zerosList s ++ [⟨0, by omega⟩])) (ξ.prob (zerosList s)) hξz_pos = 1 := by
        by_cases hlt : s < sStar
        · have hc1 : ξ.prob (zerosList s ++ [⟨0, by omega⟩]) = 1 := by rw [hξ_next, ite_eq_left (by omega)]
          have hc2 : ξ.prob (zerosList s) = 1 := by rw [hξ_curr, ite_eq_left (by omega)]
          rw [hc1, R.divPos_proof_irrel hξz_pos R.zero_lt_one hc2, R.divPos_self]
        · have hc1 : ξ.prob (zerosList s ++ [⟨0, by omega⟩]) = w := by rw [hξ_next, ite_eq_right (by omega)]
          have hc2 : ξ.prob (zerosList s) = w := by rw [hξ_curr, ite_eq_right (by omega)]
          rw [hc1, R.divPos_proof_irrel hξz_pos hw_pos hc2, R.divPos_self]
      rw [hp0_one, hq_one, klTerm_of_pos R.zero_lt_one R.zero_lt_one, R.one_mul]
      rw [R.ln_proof_irrel _ R.zero_lt_one (R.divPos_self 1 R.zero_lt_one), R.ln_one]
  -- Now evaluate ∑_{t < T} D_t(h(t)) via weighted_window_sum_eq!
  let S := horizonEnd T h
  have h1 : rSum (fun t => multiStepKL μ ξ t (h t)) T =
            rSum (fun t => (1 : R) * rSum (fun j => stepKL μ ξ (t + j)) (h t)) T :=
    rSum_congr (fun t _ => by rw [R.one_mul, multiStepKL_eq_sum_stepKL μ ξ hdom t (h t)])
  rw [h1, weighted_window_sum_eq T S h (fun _ => 1) (stepKL μ ξ) (Nat.le_refl S)]
  have hdirac : ∀ (N : Nat) (f : Nat → R), sStar < N →
      rSum (fun s => f s * (if s = sStar then R.ln (R.invPos w hw_pos) (R.invPos_pos w hw_pos) else 0)) N =
      f sStar * R.ln (R.invPos w hw_pos) (R.invPos_pos w hw_pos) := by
    intro N f hlt
    induction N with
    | zero => omega
    | succ m ihm =>
      rw [rSum_succ]
      by_cases hm : sStar < m
      · rw [ihm hm, ite_eq_right (by omega), R.mul_zero, R.add_zero]
      · have heq : m = sStar := by omega
        rw [heq, ite_eq_left rfl]
        have hprev : rSum (fun s => f s * (if s = sStar then R.ln (R.invPos w hw_pos) (R.invPos_pos w hw_pos) else 0)) sStar = 0 := by
          have hc : rSum (fun s => f s * (if s = sStar then R.ln (R.invPos w hw_pos) (R.invPos_pos w hw_pos) else 0)) sStar =
                    rSum (fun _ => (0 : R)) sStar :=
            rSum_congr (fun s hs => by rw [ite_eq_right (by omega), R.mul_zero])
          rw [hc, rSum_const, R.mul_zero]
        rw [hprev, R.zero_add]
  rw [rSum_congr (fun s _ => by rw [hstep_exact s]), hdirac S _ hsStar_lt, weightedOverlap_ones]
  change R.ofNat (overlapCount T h sStar) * _ = R.ofNat (natMaxPrefix (overlapCount T h) (horizonEnd T h)) * _
  rw [hsStar_eq]

/-! ### Theorem 5: Two-Sided Multiplicity Bounds & Exact Sublinear Phase Transition -/

/-- **Theorem 5a (Two-Sided Multiplicity Bounds for Nondecreasing Horizons):**
    For ANY nondecreasing `h : Nat → Nat` (`∀ t, 1 ≤ h t`) and ANY `T ≥ 1`:
    `min (T / 2 + 1) (h ((T - 1) / 2)) ≤ M_T(h) ≤ min T (h (T - 1))`. -/
theorem hutter5f_multiplicity_two_sided_bounds (h : Nat → Nat) (_hpos : ∀ t, 1 ≤ h t)
    (hmono : ∀ t1 t2, t1 ≤ t2 → h t1 ≤ h t2) (T : Nat) (hT : 1 ≤ T) :
    min (T / 2 + 1) (h ((T - 1) / 2)) ≤ overlapMultiplicity T h ∧
    overlapMultiplicity T h ≤ min T (h (T - 1)) := by
  refine ⟨?_, overlapMultiplicity_upper_nondecreasing T hT h hmono⟩
  let s := T - 1
  let m := (T - 1) / 2
  let k := min (T / 2 + 1) (h m)
  have hlo_le : k ≤ overlapCount T h s := by
    have hcnt : ∀ n, n ≤ T → (n - (T - k)) ≤ overlapCount n h s := by
      intro n hn
      induction n with
      | zero => omega
      | succ r ihr =>
        unfold overlapCount
        by_cases hr : T - k ≤ r
        · have hm_le : m ≤ r := by omega
          have hhr : h m ≤ h r := hmono m r hm_le
          have hcov : r ≤ s ∧ s < r + h r := by omega
          rw [ite_eq_left hcov]
          have hih := ihr (by omega)
          omega
        · have hih := ihr (by omega)
          omega
    have h1 := hcnt T (Nat.le_refl T)
    omega
  exact Nat.le_trans hlo_le (overlapCount_le_multiplicity T h s)

/-- **Theorem 5b (Exact Sublinear Phase Transition):**
    For ANY nondecreasing horizon schedule `h : Nat → Nat` (`∀ t, 1 ≤ h t`),
    uniform Cesàro convergence holds (`M_T(h) / T → 0`) **if and only if**
    the horizon grows sublinearly (`h(T) / T → 0`). -/
theorem hutter5f_sublinear_phase_transition (h : Nat → Nat) (hpos : ∀ t, 1 ≤ h t)
    (hmono : ∀ t1 t2, t1 ≤ t2 → h t1 ≤ h t2) :
    (∀ ε : R, 0 < ε → ∃ T0 : Nat, 1 ≤ T0 ∧ ∀ T : Nat, T0 ≤ T →
      R.ofNat (overlapMultiplicity T h) < ε * R.ofNat T) ↔
    (∀ ε : R, 0 < ε → ∃ T0 : Nat, 1 ≤ T0 ∧ ∀ T : Nat, T0 ≤ T →
      R.ofNat (h T) < ε * R.ofNat T) := by
  constructor
  · intro hM ε hε
    let ε1 : R := if ε ≤ 1 then ε else 1
    have hε1_pos : 0 < ε1 := by
      dsimp only [ε1]; split; exact hε; exact R.zero_lt_one
    have hε1_le_ε : ε1 ≤ ε := by
      dsimp only [ε1]; split; exact R.le_refl ε; rename_i hn; exact (R.lt_iff_not_le.mpr hn).1
    have hε1_le_one : ε1 ≤ 1 := by
      dsimp only [ε1]; split; assumption; exact R.le_refl 1
    let halfEps := ε1 * R.ofQ (Q.invPow2 2)
    have hhalf_pos : 0 < halfEps := R.mul_pos hε1_pos (R.ofQ_lt_ofQ (Q.invPow2_pos 2))
    obtain ⟨T0, hT0, hMT⟩ := hM halfEps hhalf_pos
    refine ⟨max T0 2, by omega, fun T hT => ?_⟩
    let T' := 2 * T + 1
    have hT'_ge : T0 ≤ T' := by omega
    have hbd := hMT T' hT'_ge
    have hlo := (hutter5f_multiplicity_two_sided_bounds h hpos hmono T' (by omega)).1
    have hm_eq : (T' - 1) / 2 = T := by omega
    have hd_eq : T' / 2 + 1 = T + 1 := by omega
    rw [hm_eq, hd_eq] at hlo
    have h4q : R.ofQ (Q.invPow2 2) * R.ofNat 4 = 1 := by
      change R.ofQ (Q.invPow2 2 * Q.ofNat 4) = R.ofQ 1
      congr 1; apply Quotient.sound; show QPre.equiv _ _; unfold QPre.equiv QPre.mul QPre.ofNat; rfl
    have hT'_lt4 : R.ofNat T' ≤ R.ofNat 4 * R.ofNat T := by
      rw [← R.ofNat_mul]; exact R.ofNat_le_ofNat (by omega)
    have hhalf_T'_le_T1 : halfEps * R.ofNat T' ≤ R.ofNat (T + 1) := by
      have h1 : halfEps ≤ R.ofQ (Q.invPow2 2) := by
        dsimp only [halfEps]
        calc ε1 * R.ofQ (Q.invPow2 2) ≤ 1 * R.ofQ (Q.invPow2 2) :=
              R.mul_le_mul_of_nonneg_right hε1_le_one (R.ofQ_le_ofQ (Q.invPow2_pos 2).1)
          _ = R.ofQ (Q.invPow2 2) := R.one_mul _
      have h2 : R.ofNat T' ≤ R.ofNat 4 * R.ofNat (T + 1) := by
        rw [← R.ofNat_mul]; exact R.ofNat_le_ofNat (by omega)
      calc halfEps * R.ofNat T'
          ≤ R.ofQ (Q.invPow2 2) * R.ofNat T' := R.mul_le_mul_of_nonneg_right h1 (R.ofNat_nonneg T')
        _ ≤ R.ofQ (Q.invPow2 2) * (R.ofNat 4 * R.ofNat (T + 1)) :=
            R.mul_le_mul_of_nonneg_left h2 (R.ofQ_le_ofQ (Q.invPow2_pos 2).1)
        _ = (R.ofQ (Q.invPow2 2) * R.ofNat 4) * R.ofNat (T + 1) := (R.mul_assoc _ _ _).symm
        _ = R.ofNat (T + 1) := by rw [h4q, R.one_mul]
    have hmin_lt_T1 : R.ofNat (min (T + 1) (h T)) < R.ofNat (T + 1) :=
      R.lt_of_le_of_lt (R.ofNat_le_ofNat hlo) (R.lt_of_lt_of_le hbd hhalf_T'_le_T1)
    have hmin_eq : min (T + 1) (h T) = h T := by
      by_cases hle : h T ≤ T + 1
      · exact Nat.min_eq_right hle
      · have heq : min (T + 1) (h T) = T + 1 := Nat.min_eq_left (by omega)
        rw [heq] at hmin_lt_T1
        exact absurd rfl hmin_lt_T1.2
    rw [hmin_eq] at hlo
    have h1 : R.ofNat (h T) < halfEps * R.ofNat T' := R.lt_of_le_of_lt (R.ofNat_le_ofNat hlo) hbd
    have h2 : halfEps * R.ofNat T' ≤ ε * R.ofNat T := by
      calc halfEps * R.ofNat T'
          ≤ halfEps * (R.ofNat 4 * R.ofNat T) := R.mul_le_mul_of_nonneg_left hT'_lt4 hhalf_pos.1
        _ = ε1 * ((R.ofQ (Q.invPow2 2) * R.ofNat 4) * R.ofNat T) := by
            dsimp only [halfEps]; rw [R.mul_assoc ε1, R.mul_assoc (R.ofQ (Q.invPow2 2))]
        _ = ε1 * R.ofNat T := by rw [h4q, R.one_mul]
        _ ≤ ε * R.ofNat T := R.mul_le_mul_of_nonneg_right hε1_le_ε (R.ofNat_nonneg T)
    exact R.lt_of_lt_of_le h1 h2
  · intro hh ε hε
    obtain ⟨T0, hT0, hhT⟩ := hh ε hε
    refine ⟨T0 + 1, by omega, fun T hT => ?_⟩
    have hup := (hutter5f_multiplicity_two_sided_bounds h hpos hmono T (by omega)).2
    have h1 : overlapMultiplicity T h ≤ h (T - 1) := Nat.le_trans hup (Nat.min_le_right _ _)
    have h2 : h (T - 1) ≤ h T := hmono (T - 1) T (by omega)
    exact R.lt_of_le_of_lt (R.ofNat_le_ofNat (Nat.le_trans h1 h2)) (hhT T (by omega))

/-! ### Theorem 6: Active / Reactive AIXI Growing-Horizon Posterior Convergence -/

/-- **Theorem 6 (Active AIXI Growing-Horizon Posterior Convergence):**
    For any reactive environment `μ_env : ReactiveEnv Act Obs`, any policy `π : Policy Act Obs`,
    any dominating semimeasure `ξ` over `Act × Obs` histories with prior weight `w` on `reactiveMeasure hO μ_env π`,
    and any nondecreasing horizon schedule `h : Nat → Nat` (`h t ≥ 1`):
    both the cumulative bound `∑_{t < T} D_t(h(t)) ≤ M_T(h) * ln(1/w)` and the universal
    `1/h(t)`-weighted summability `∑_{t < T} D_t(h(t)) / h(t) ≤ ln(1/w)` hold! -/
theorem hutter5f_reactive_aixi_growing_horizon {Act Obs : Nat} (hO : 0 < Obs)
    (μ_env : ReactiveEnv Act Obs) (π : Policy Act Obs)
    (ξ : Semimeasure (Act * Obs)) {w : R}
    (hdom : Dominates ξ (reactiveMeasure hO μ_env π) w)
    (h : Nat → Nat) (hpos : ∀ t, 1 ≤ h t) (hmono : ∀ t1 t2, t1 ≤ t2 → h t1 ≤ h t2) (T : Nat) :
    rSum (fun t => multiStepKL (reactiveMeasure hO μ_env π) ξ t (h t)) T ≤
      R.ofNat (overlapMultiplicity T h) * R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) ∧
    rSum (fun t => R.divPos (multiStepKL (reactiveMeasure hO μ_env π) ξ t (h t))
                            (R.ofNat (h t)) (R.ofNat_pos (hpos t))) T ≤
      R.ln (R.invPos w hdom.w_pos) (R.invPos_pos w hdom.w_pos) :=
  ⟨hutter5f_cumulative_kl_bound (reactiveMeasure hO μ_env π) ξ hdom h T,
   hutter5f_weighted_summability_nondecreasing (reactiveMeasure hO μ_env π) ξ hdom h hpos hmono T⟩

end Hutter5f

#print axioms Hutter5f.hutter5f_cumulative_kl_bound
#print axioms Hutter5f.hutter5f_cumulative_tvSq_bound
#print axioms Hutter5f.hutter5f_weighted_summability_nondecreasing
#print axioms Hutter5f.hutter5f_cesaro_rate
#print axioms Hutter5f.hutter5f_mistake_count_bound
#print axioms Hutter5f.hutter5f_exact_minimax_tightness
#print axioms Hutter5f.hutter5f_multiplicity_two_sided_bounds
#print axioms Hutter5f.hutter5f_sublinear_phase_transition
#print axioms Hutter5f.hutter5f_reactive_aixi_growing_horizon
