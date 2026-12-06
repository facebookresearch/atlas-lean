/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.LambertWFunction
public import MathlibExt.Probability.Distributions.Gumbel
public import CSLibExt.Bioinformatics.Alignment.ScoreSignificance.TwoSequence
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageWanted

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators

/-- Principal real Lambert branch on `x > -exp (-1)`, extended by zero elsewhere. -/
noncomputable def principalLambertW (x : ℝ) : ℝ :=
  if hx : -exp (-1) < x then
    (Classical.choose (MetaMathlibExt.existsUnique_lambertMap_preimage x hx).exists).val
  else 0

/-- Lower real Lambert branch on `[-exp (-1), 0)`, extended by zero elsewhere. -/
noncomputable def lowerLambertW (x : ℝ) : ℝ :=
  if hx : -exp (-1) ≤ x ∧ x < 0 then
    (Classical.choose
      (MetaMathlibExt.existsUnique_lambertMap_lower_preimage hx.1 hx.2).exists).val
  else 0

/-- The reference centering: `log (AN)` for `p = 0`, and
`p W₀ ((AN)^(1/p)/p)` or `p W₋₁ ((AN)^(1/p)/p)` for positive or negative `p`.
For negative `p` the lower-branch formula has its intended meaning eventually in `N`. -/
noncomputable def referenceCenter (A p : ℝ) (N : ℕ) : ℝ :=
  if p = 0 then log (A * N)
  else if 0 < p then p * principalLambertW ((A * N) ^ (1 / p) / p)
  else p * lowerLambertW ((A * N) ^ (1 / p) / p)

/-- For `k < N`, the `(k+1)`-st slowest of the first `N` observations,
namely the ascending order statistic `T_{N-k,N}`. For `k ≥ N` the value is zero.
The sample indices `0, …, N-1` correspond to the searchers `1, …, N`. -/
noncomputable def slowestOrderStatistic {Ω : Type*} (τ : ℕ → Ω → ℝ)
    (k N : ℕ) (ω : Ω) : ℝ :=
  (((List.range N).map (fun i => τ i ω)).mergeSort
    (fun x y => decide (y ≤ x))).getD k 0

/-- The limit variable `-log (E₁ + ⋯ + E_{k+1})`, with `E₁` indexed by zero. -/
noncomputable def logArrival {Ω : Type*} (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  -log (∑ i ∈ Finset.range (k + 1), E i ω)

/-- **Gumbel-type limits of the slowest first-passage times.**
The `τ i` are independent copies of a measurable, almost surely positive, finite real
first-passage time. Its survival function has tail
`S(t) ~ A (λt)^(-p) exp (-λt)`, with `A > 0`, `λ > 0`, and arbitrary real `p`.
The exact binomial order-statistic law holds for every `k < N` and real threshold.
For every `b` with `b N - referenceCenter A p N → 0`, the centered order statistics
converge to `logArrival E k` for independent measurable unit-rate exponentials `E`.
Its CDF is `Γ(k+1, exp(-y))/k!`, where the upper incomplete gamma is written as
`∫ u in Ici (exp (-y)), u^k exp(-u)`. At `k = 0` this is the standard Gumbel CDF.
The joint vector is ordered from the `(k+1)`-st slowest to the slowest, and uses the
same exponential sequence for all its coordinates.

The lower-branch argument is in `(-exp (-1), 0)` eventually when `p < 0`.
Both `log(AN) - p log(log(AN))` (on the eventual domain `AN > e`) and the
absolute-value correction to the source's logarithmic centering are admissible.
Every admissible centering satisfies `AN b_N^(-p) exp(-b_N) → 1`.
The finite-real and measurability assumptions specify the random variables in the source.
The Poisson asymptotic prerequisite is
`Cslib.Bioinformatics.Alignment.ScoreSignificance.TwoSequence.tendsto_elemSymm`.

Source: S. D. Lawley and J. Johnson, "Slowest first passage times, redundancy, and
menopause timing", Journal of Mathematical Biology (2023),
https://doi.org/10.1007/s00285-023-01921-9; arXiv:2206.09255v2,
Theorem 1, Corollary 3, and equations (6), (10)–(11)
(journal version: Theorem 1 and Corollary 1).
Equation (11) is read with absolute values for negative `p`. -/
theorem_wanted slowest_firstPassage_limits
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hindep : iIndepFun τ P) (hident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < τ 0 ω)
    (E : ℕ → Ω' → ℝ) (hE : ∀ i, Measurable (E i))
    (hEindep : iIndepFun E Q) (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    (A rate p : ℝ) (hA : 0 < A) (hRate : 0 < rate) :
    let S := fun t : ℝ => (P {ω | t < τ 0 ω}).toReal
    (∀ N k : ℕ, k < N → ∀ t : ℝ,
      (P {ω | slowestOrderStatistic τ k N ω ≤ t}).toReal =
        ∑ i ∈ Finset.range (k + 1),
          (N.choose i : ℝ) * (1 - S t) ^ (N - i) * S t ^ i) ∧
    (∀ (htail : Asymptotics.IsEquivalent atTop S
      (fun t : ℝ => A * (rate * t) ^ (-p) * exp (-rate * t))),
    (p < 0 → ∀ᶠ N : ℕ in atTop,
      -exp (-1) < (A * N) ^ (1 / p) / p ∧ (A * N) ^ (1 / p) / p < 0) ∧
    (∀ᶠ N : ℕ in atTop, exp 1 < A * N) ∧
    Tendsto (fun N : ℕ => log (A * N) - p * log (log (A * N)) -
      referenceCenter A p N) atTop (𝓝 0) ∧
    (p ≠ 0 → Tendsto (fun N : ℕ => log (A * N) -
      p * log (abs (log (abs ((A * N) ^ (1 / p) / p)))) - p * log (abs p) -
        referenceCenter A p N) atTop (𝓝 0)) ∧
    (∀ b : ℕ → ℝ,
      Tendsto (fun N => b N - referenceCenter A p N) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => A * N * (b N) ^ (-p) * exp (-b N)) atTop (𝓝 1) ∧
      (∀ k : ℕ,
        TendstoInDistribution (fun N ω => rate * slowestOrderStatistic τ k N ω - b N)
          atTop (logArrival E k) (fun _ => P) Q ∧
        (∀ y : ℝ, (Q {ω | logArrival E k ω ≤ y}).toReal =
          (∫ u in Set.Ici (exp (-y)), u ^ k * exp (-u)) / (k.factorial : ℝ)) ∧
        (∀ y : ℝ, Tendsto
          (fun N => (P {ω | rate * slowestOrderStatistic τ k N ω - b N ≤ y}).toReal)
          atTop (𝓝 ((∫ u in Set.Ici (exp (-y)), u ^ k * exp (-u)) /
            (k.factorial : ℝ)))) ∧
        TendstoInDistribution
          (fun N ω => fun j : Fin (k + 1) =>
            rate * slowestOrderStatistic τ (k - j.val) N ω - b N)
          atTop (fun ω => fun j : Fin (k + 1) => logArrival E (k - j.val) ω)
          (fun _ => P) Q)) ∧
    (∀ y : ℝ, (Q {ω | logArrival E 0 ω ≤ y}).toReal = gumbelCDF 0 1 y))

end WantedExt.Biology.SlowestFirstPassageWanted
