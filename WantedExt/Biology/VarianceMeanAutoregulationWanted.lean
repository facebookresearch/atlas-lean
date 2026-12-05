/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace WantedExt.Biology.VarianceMeanAutoregulationWanted

open scoped BigOperators

/-- The relative growth rate `h n = f n / g n` of a single gene: `f n` is the
birth rate from `n - 1` to `n` and `g n` the per-molecule degradation rate, so the
death rate from `n` to `n - 1` is `n * g n`. Only values at `n ≥ 1` carry the
biological meaning; the value at `0` is a totalized formula. -/
noncomputable def relGrowth (f g : ℕ → ℝ) : ℕ → ℝ := fun n => f n / g n

/-- The stationary mean `∑' n, n * P n` of the mRNA (or protein) count, where
`P n` is the stationary probability of count `n`. The sum is totalized; the
wanted theorem assumes it is summable. -/
noncomputable def statMean (P : ℕ → ℝ) : ℝ := ∑' (n : ℕ), (n : ℝ) * P n

/-- The stationary variance `∑' n, (n - mean)^2 * P n` of the count, with
`mean = statMean P`. The sum is totalized; the wanted theorem assumes finite
second moment. -/
noncomputable def statVariance (P : ℕ → ℝ) : ℝ :=
  ∑' (n : ℕ), (((n : ℝ) - statMean P) ^ 2 * P n)

/-- The variance-to-mean ratio `Var(X) / E[X]` at stationarity. Real division is
totalized; the wanted theorem's hypotheses force a positive mean. -/
noncomputable def vmr (P : ℕ → ℝ) : ℝ := statVariance P / statMean P

/-- **Variance-to-mean ratio and autoregulation of a single gene.**
Let `X` be the mRNA (or protein) count of an autonomously expressed gene,
modelled as a birth-death chain with birth rates `f n ≥ 0` (from `n - 1` to `n`)
and per-molecule degradation rates `g n > 0`, with `f 1 > 0`, and let
`P` be a stationary distribution with finite mean and variance, so
`P n = P (n - 1) * h n / n` with `h = relGrowth f g`.
The gene has positive (negative) autoregulation if `h (n+1) > h n`
(`h (n+1) < h n`) for some `n ≥ 1`.

*Lemma.* If `h` is nondecreasing on positive levels then `VMR ≥ 1`; if `h` is
nonincreasing then `VMR ≤ 1`; in either case equality holds iff `h` is constant.
*Proposition.* Hence `VMR > 1` implies positive autoregulation at some level,
`VMR < 1` implies negative autoregulation at some level, and `VMR = 1` means
either no autoregulation or both signs at different levels. Only positivity of
`g` is used; no shape assumption on the degradation rates is needed.
For constant `h` the stationary law is Poisson (background fact, not stated).

Finite mean and variance are rendered as summability of `n * P n` and
`n^2 * P n`; monotonicity, constancy and autoregulation are indexed by
`∀/∃ n, ... (n+1) ... (n+2)` so only positive levels are constrained.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), single-gene
setup (Eq. (1)), Example 1, Lemma 1, Proposition 1 and the proof of Lemma 1,
https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285. -/
public theorem_wanted vmr_autoregulation (f g P : ℕ → ℝ)
    (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1))
    (hf1 : 0 < f 1)
    (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    ((∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2)) → 1 ≤ vmr P) ∧
    ((∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1)) → vmr P ≤ 1) ∧
    ((∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2)) →
      (vmr P = 1 ↔ ∃ c, ∀ n, relGrowth f g (n + 1) = c)) ∧
    ((∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1)) →
      (vmr P = 1 ↔ ∃ c, ∀ n, relGrowth f g (n + 1) = c)) ∧
    (1 < vmr P → ∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) ∧
    (vmr P < 1 → ∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1)) ∧
    (vmr P = 1 → (∃ c, ∀ n, relGrowth f g (n + 1) = c) ∨
      ((∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) ∧
        (∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1))))

end WantedExt.Biology.VarianceMeanAutoregulationWanted
