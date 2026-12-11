# Resolution of Hutter's Open Problem 5f (`CPCUH`): Growing-Horizon Posterior Convergence (`arXiv:0907.0746v1`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR](https://img.shields.io/badge/unsolved--science-PR_%234798-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4798)
[![Verify Lean 4](https://github.com/sntntHb/hutter-5f-growing-horizon-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/hutter-5f-growing-horizon-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076116.svg)](https://doi.org/10.5281/zenodo.25076116)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) first-principles resolution of **Section 5, Problem 5f (`CPCUH`)** from Marcus Hutter, *Open Problems in Universal Induction & Intelligence* (`arXiv:0907.0746v1`, `ARXC-30011`): quantifying and proving posterior convergence rates for a dominating Bayesian mixture $\xi \ge w\mu$ under a slowly growing lookahead horizon $h(t)$.

## Main Results

For any finite-alphabet measure $\mu$ (including active/reactive AIXI interaction measures), any dominating semimeasure $\xi \ge w\mu$ ($w \in (0, 1]$), and any horizon schedule $h : \mathbb{N} \to \mathbb{N}_+$ with overlap multiplicity $M_T(h) := \max_s \lvert \{t < T : t \le s < t + h(t)\} \rvert$:

1. **Cumulative KL & TV Bounds (`hutter5f_cumulative_kl_bound`, `hutter5f_cumulative_tvSq_bound`):**
   $$\sum_{t=0}^{T-1} \Delta_t^{\mathrm{TV}}(h(t)) \;\le\; \sum_{t=0}^{T-1} D_t(h(t)) \;\le\; M_T(h) \ln(1/w).$$
2. **Universal $1/h(t)$-Weighted Summability (`hutter5f_weighted_summability_nondecreasing`):** For every nondecreasing $h$, $\sum_{t < T} D_t(h(t)) / h(t) \le \ln(1/w)$.
3. **Cesàro Rate & Mistake-Count Bound (`hutter5f_cesaro_rate`, `hutter5f_mistake_count_bound`):** For nondecreasing $h$, $\frac{1}{T}\sum_{t < T} D_t(h(t)) \le \frac{h(T-1)}{T}\ln(1/w)$ and $\lvert \{t < T : D_t(h(t)) \ge \varepsilon\} \rvert \cdot \varepsilon \le M_T(h)\ln(1/w)$.
4. **Exact Minimax Tightness with Constant 1 (`hutter5f_exact_minimax_tightness`):** For every $h$, $T \ge 1$, and $w \in (0, 1)$, an explicit 2-environment binary mixture $\xi = w\mu + (1-w)\nu$ attains $\sum_{t < T} D_t(h(t)) = M_T(h)\ln(1/w)$ **exactly**.
5. **Exact Sublinear Phase Transition (`hutter5f_multiplicity_two_sided_bounds`, `hutter5f_sublinear_phase_transition`):** For nondecreasing $h$, uniform Cesàro convergence ($M_T(h)/T \to 0$) holds **if and only if** $h(T) = o(T)$.
6. **Active / Reactive AIXI Extension (`hutter5f_reactive_aixi_growing_horizon`):** Both cumulative and $1/h(t)$-weighted summability bounds hold verbatim for active reactive environments and arbitrary policies.

*Scope note:* Completely disjoint from open PRs `#3296` (Problem 4i), `#3345` (Problem 4k), and `#4754` (spec audit on 5j and 6d).

## Files

- [`Hutter5fGrowingHorizon.lean`](Hutter5fGrowingHorizon.lean) — 5,538-line standalone pure Lean 4 (`Init`-only) formalization building `Q`, `R`, bisection, `sqrt`, `exp`, `ln`, `Measure`, `Semimeasure`, and `ReactiveEnv` from scratch (9 main exported theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier (static audit, 245 horizon multiplicity/weighted-overlap checks, 48 exact minimax tightness checks, and reactive AIXI stochastic mixture verification).
- [`REPORT.md`](REPORT.md) — complete proof and verification summary.

## Verification

```bash
lean Hutter5fGrowingHorizon.lean
python verify_all.py
```

Requires Lean 4 `v4.36.0` and Python 3.10+.
