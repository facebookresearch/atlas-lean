/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace WantedExt.Biology.EwensPitmanLinearConcentrationWanted

abbrev SamplePartition (m : ℕ) := Finpartition (Finset.univ : Finset (Fin m))

local instance (m : ℕ) : MeasurableSpace (SamplePartition m) := ⊤

noncomputable def blockCount {m : ℕ} (π : SamplePartition m) : ℝ := π.parts.card

noncomputable def meanCoeff (α lam : ℝ) : ℝ :=
  if α = 0 then lam * Real.log (1 + 1 / lam)
  else lam / α * (Real.rpow (1 + 1 / lam) α - 1)

noncomputable def varianceCoeff (α lam : ℝ) : ℝ :=
  if α = 0 then lam * Real.log (1 + 1 / lam) - lam / (lam + 1)
  else lam / α * (Real.rpow (1 + 1 / lam) (2 * α) * (1 - α / (1 + lam)) -
    Real.rpow (1 + 1 / lam) α)

/-- **Central limit theorem for Ewens–Pitman blocks with linearly growing concentration.**
Let `0 ≤ α < 1` and `λ > 0`. For each positive sample size `n`, `P n m` is the law of the
partition after `m ≤ n` elements, with concentration `θ = λ n` fixed throughout that sample.
Partitions use `Fin m`, relabeling `{1, …, m}`, with the full discrete measurable space.
The seating rule is specified by `hstep`: if `π'` restricts to `π` on the first `m` elements,
then `P n (m + 1) {π'} = P n m {π}` times the seating probability. A singleton block containing
the last element has probability `(λ n + α k) / (λ n + m)`; otherwise, joining an old block of
size `r` has probability `(r - α) / (λ n + m)`. Here `k` is the number of blocks of `π`, and
`r` is the size of the last element's block in `π'` minus one. Restriction is expressed by
preservation of the relation of belonging to the same block. At `m = 0`, the probability law
is necessarily concentrated on the unique empty partition, and the first element starts a
block with probability one. No relation between different rows `n` of the family is assumed.

Write `K_n = blockCount` under `P n n`, and set `b = 1 + 1 / λ`. The coefficients are
`m = meanCoeff α λ = (λ / α) (b^α - 1)` and
`s² = varianceCoeff α λ = (λ / α) (b^(2α) (1 - α / (1 + λ)) - b^α)` for `α > 0`;
at `α = 0` they are `λ log b` and `λ log b - λ / (λ + 1)`. Powers here are real powers.
As `n → ∞`, the following hold:

1. `E[K_n] = n m + O(1)`, with an eventually bounded absolute remainder;
2. `Var(K_n) = n s² + O(1)`, with an eventually bounded absolute remainder;
3. `K_n / n → m` in probability: for every `ε > 0`, `P(|K_n / n - m| ≥ ε) → 0`;
4. `(K_n - n m) / sqrt(n s²)` converges weakly to the standard normal law;
5. `meanCoeff a λ → meanCoeff 0 λ` as `a → 0+`;
6. `varianceCoeff a λ → varianceCoeff 0 λ` as `a → 0+`.

The finite partition spaces ensure that the block counts have finite second moments.
At `n = 0`, the empty partition gives `K_0 = 0`; Lean's convention `x / 0 = 0` fixes the
normalized variables at that one index and does not affect the limits.

Source: Claudia Contardi, Emanuele Dolera and Stefano Favaro, "Laws of large numbers and
central limit theorem for Ewens-Pitman model", Electron. J. Probab. 30 (2025), 1–51,
https://doi.org/10.1214/25-EJP1457. Numbering follows arXiv:2412.11493 (2024), Theorem 1.2
and Propositions 2.1–2.3, https://doi.org/10.48550/arXiv.2412.11493. -/
theorem_wanted tendsto_blockCount_linear_concentration
    (α lam : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1) (hlam : 0 < lam)
    (P : (n m : ℕ) → ProbabilityMeasure (SamplePartition m))
    (hstep : ∀ n m : ℕ, 0 < n → m < n →
      ∀ (π : SamplePartition m) (π' : SamplePartition (m + 1)),
        (∀ i j : Fin m, i ∈ π.part j ↔
          Fin.castSucc i ∈ π'.part (Fin.castSucc j)) →
        (P n (m + 1) : Measure (SamplePartition (m + 1))) {π'} =
          (P n m : Measure (SamplePartition m)) {π} *
            ENNReal.ofReal
              (if (π'.part (Fin.last m)).card = 1 then
                (lam * (n : ℝ) + α * blockCount π) / (lam * (n : ℝ) + (m : ℝ))
              else
                (((π'.part (Fin.last m)).card : ℝ) - 1 - α) /
                  (lam * (n : ℝ) + (m : ℝ)))) :
    let m := meanCoeff α lam
    let s₂ := varianceCoeff α lam
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |(∫ π, blockCount π ∂(P n n : Measure (SamplePartition n))) - (n : ℝ) * m| ≤ C) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |variance blockCount (P n n : Measure (SamplePartition n)) - (n : ℝ) * s₂| ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => (P n n : Measure (SamplePartition n))
        {π | ε ≤ |blockCount π / (n : ℝ) - m|}) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun (n : ℕ) (π : SamplePartition n) =>
        (blockCount π - (n : ℝ) * m) / Real.sqrt ((n : ℝ) * s₂))
      atTop (id : ℝ → ℝ)
      (fun n : ℕ => (P n n : Measure (SamplePartition n))) (gaussianReal 0 1) ∧
    Tendsto (fun a : ℝ => meanCoeff a lam) (𝓝[>] 0) (𝓝 (meanCoeff 0 lam)) ∧
    Tendsto (fun a : ℝ => varianceCoeff a lam) (𝓝[>] 0) (𝓝 (varianceCoeff 0 lam))

end WantedExt.Biology.EwensPitmanLinearConcentrationWanted
