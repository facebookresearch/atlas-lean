/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Simple median Mendelian randomization estimator

Let `β̂₁, …, β̂_J` be the single-SNP ratio estimates (`ratioEstimate`) for `J ≥ 1` genetic
variants, and let `β̂_(1) ≤ … ≤ β̂_(J)` denote their order statistics. The simple median
Mendelian randomization estimator is `β̂_(k+1)` when `J = 2 * k + 1` and
`(β̂_(k) + β̂_(k+1)) / 2` when `J = 2 * k`.

`β̂_M` has a 50% breakdown point: as sample size `N → ∞`, with `J` fixed, if strictly more
than `J / 2` genetic variants are valid instrumental variables (so their ratio estimates
converge in probability to the true causal effect `β`), then `β̂_M` converges in probability
to `β`, whatever the estimates of the remaining, invalid variants do.

Sources: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965 (PMC4849733).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Filter.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted

open MeasureTheory Filter
open scoped Topology
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)

/-- The simple median of reals `x_1, …, x_J` with order statistics `x_(1) ≤ ⋯ ≤ x_(J)`:
`x_(k+1)` when `J = 2k + 1` is odd, `(x_(k) + x_(k+1)) / 2` when `J = 2k ≥ 2` is even, and `0` when
`J = 0`, by convention. -/
noncomputable def simpleMedian {J : ℕ} (x : Fin J → ℝ) : ℝ :=
  if _hJ : J = 0 then 0
  else if _hodd : Odd J then x (Tuple.sort x ⟨J / 2, by omega⟩)
  else (x (Tuple.sort x ⟨J / 2 - 1, by omega⟩) + x (Tuple.sort x ⟨J / 2, by omega⟩)) / 2

/-- The simple median Mendelian randomization estimator: for gene–exposure estimates `b_X(j)` and
gene–outcome estimates `b_Y(j)` of `J` variants, the simple median of the single-SNP ratio
estimates `β̂_j = b_Y(j) / b_X(j)`, that is `β̂_(k+1)` when `J = 2k + 1` and
`(β̂_(k) + β̂_(k+1)) / 2` when `J = 2k ≥ 2`. It is `0` when `J = 0`, and a ratio is taken to be `0`
where `b_X(j) = 0`. Bowden, Davey Smith, Haycock and Burgess (2016) use `J ≥ 1` variants with
nonzero gene–exposure estimates.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, Genetic Epidemiology 40 (2016),
304–314. -/
noncomputable def simpleMedianMREstimator {J : ℕ} (bX bY : Fin J → ℝ) : ℝ :=
  simpleMedian (fun j => ratioEstimate bX bY j)

/-- **Consistency of the simple median estimator with a majority of valid instruments.** With
`J ≥ 1` fixed and sample size `N → ∞` (Bowden, Davey Smith, Haycock and Burgess 2016),
if strictly more than `J / 2` variants are valid instruments, in the sense that their ratio
estimates converge in probability to the true causal effect `β`, then the simple median of the
`J` ratio estimates converges in probability to `β`, assuming only that every gene–exposure
estimate, invalid variants included, is almost surely nonzero.

Well-definedness, stated separately from the convergence hypothesis below: every gene–exposure
estimate `bX N j` is almost surely nonzero, for every sample size `N` and every variant `j`, so
each single-SNP ratio is a genuine ratio rather than the value `0` given by the convention
`x / 0 = 0`. This reflects the source's ratio-estimate convention and instrument-relevance
condition.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965 (PMC4849733). -/
public theorem_wanted tendstoInMeasure_simpleMedianMREstimator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ} (hJ : 0 < J)
    (Valid : Finset (Fin J)) (hValid : (J : ℝ) / 2 < (Valid.card : ℝ))
    (β : ℝ)
    (bX bY : ℕ → Fin J → Ω → ℝ)
    (hXne : ∀ (N : ℕ) (j : Fin J), ∀ᵐ ω ∂μ, bX N j ω ≠ 0)
    (hValidConv : ∀ j ∈ Valid, TendstoInMeasure μ
      (fun N ω => ratioEstimate (fun k => bX N k ω) (fun k => bY N k ω) j) atTop
      (fun _ => β)) :
    TendstoInMeasure μ
      (fun N ω => simpleMedianMREstimator (fun k => bX N k ω) (fun k => bY N k ω))
      atTop (fun _ => β)

end WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
