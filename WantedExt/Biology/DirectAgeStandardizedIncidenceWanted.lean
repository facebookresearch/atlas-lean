/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Demography.LifeTable
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Direct age-standardized incidence rate
-/

@[expose] public section

namespace WantedExt.Biology.DirectAgeStandardizedIncidenceWanted

open MeasureTheory ProbabilityTheory MathlibExt.Biology.Demography.LifeTable
open scoped BigOperators

/-- Incident cases divided by person-years at risk. The statistical interpretation
requires positive exposure; division by zero is totalized to zero. -/
noncomputable def ageSpecificIncidenceRate (d : ℕ) (Y : ℝ) : ℝ :=
  (d : ℝ) / Y

/-- Incidence directly standardized to the fixed standard sizes `w`, using the
life-table standardization model. Standard weights are nonnegative and sum to one
in the statistical result below. -/
noncomputable def ageStandardizedIncidenceRate {ι : Type*} [Fintype ι]
    (w Y : ι → ℝ) (d : ι → ℕ) : ℝ :=
  directlyStandardizedRate w (fun i => ageSpecificIncidenceRate (d i) (Y i))

/-- Plug-in estimate of the sampling variance of the directly standardized incidence
rate: `∑ i, w i ^ 2 * d i / Y i ^ 2`. Exposures are positive in the statistical model. -/
noncomputable def ageStandardizedIncidenceVarianceEstimate {ι : Type*} [Fintype ι]
    (w Y : ι → ℝ) (d : ι → ℕ) : ℝ :=
  ∑ i, w i ^ 2 * (d i : ℝ) / Y i ^ 2

/-- **Direct age-standardized incidence under independent Poisson sampling.**
For finitely many age groups, positive person-years `Y`, nonnegative true incidence
rates `rate`, and fixed nonnegative standard weights `w` summing to one, let the incident
counts `d i` be independent with law `Poisson (rate i * Y i)`. The standardized rate is
`∑ i, w i * (d i / Y i)`. Its expectation is the standard population's crude rate
`crudeRate w rate = ∑ i, w i * rate i`, and its variance is `∑ i, w i ^ 2 * rate i / Y i`.
The plug-in variance estimate `∑ i, w i ^ 2 * d i / Y i ^ 2` is unbiased for this variance.

For any second population satisfying the same model with the same standard weights,
identical true age-specific rates give identical expected standardized rates, and
componentwise ordered true rates give ordered expectations. The second population
may have a different probability space and different exposures; neither the study
populations' age compositions nor independence between populations is required.

Probability measures and natural-valued counts make the sampling model explicit.
`HasLaw` includes almost-everywhere measurability. Nonnegative `rate` ensures that
`Real.toNNReal (rate i * Y i)` is the stated Poisson mean, including zero rates.
The weight normalization excludes an empty set of age groups.

Sources: E. Steliarova-Foucher, M. Colombet, L. A. G. Ries et al.,
"International incidence of childhood cancer, 2001-10: a population-based registry study",
The Lancet Oncology 18 (2017), Statistical analysis,
https://doi.org/10.1016/S1470-2045(17)30186-9;
GBD 2017 Inflammatory Bowel Disease Collaborators, "The global, regional, and national
burden of inflammatory bowel disease in 195 countries and territories, 1990-2017",
The Lancet Gastroenterology & Hepatology 5 (2020), 17-30, Methods,
https://doi.org/10.1016/S2468-1253(19)30333-4.
The moment and comparison clauses use the independent Poisson sampling model. -/
theorem_wanted direct_age_standardized_incidence_rate {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ι → Ω → ℕ) (w Y rate : ι → ℝ)
    (hY : ∀ i, 0 < Y i) (hRate : ∀ i, 0 ≤ rate i)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hind : iIndepFun d P)
    (hlaw : ∀ i, HasLaw (d i) (poissonMeasure (Real.toNNReal (rate i * Y i))) P) :
    (∀ ω, ageStandardizedIncidenceRate w Y (fun i => d i ω) =
      ∑ i, w i * ((d i ω : ℝ) / Y i)) ∧
    ((∫ ω, ageStandardizedIncidenceRate w Y (fun i => d i ω) ∂P) = crudeRate w rate) ∧
    (crudeRate w rate = ∑ i, w i * rate i) ∧
    (variance (fun ω => ageStandardizedIncidenceRate w Y (fun i => d i ω)) P =
      ∑ i, w i ^ 2 * rate i / Y i) ∧
    ((∫ ω, ageStandardizedIncidenceVarianceEstimate w Y (fun i => d i ω) ∂P) =
      variance (fun ω => ageStandardizedIncidenceRate w Y (fun i => d i ω)) P) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
      (hP' : IsProbabilityMeasure P') (d' : ι → Ω' → ℕ) (Y' rate' : ι → ℝ)
      (hY' : ∀ i, 0 < Y' i) (hRate' : ∀ i, 0 ≤ rate' i)
      (hind' : iIndepFun d' P')
      (hlaw' : ∀ i, HasLaw (d' i) (poissonMeasure (Real.toNNReal (rate' i * Y' i))) P'),
      ((∀ i, rate i = rate' i) →
        (∫ ω, ageStandardizedIncidenceRate w Y (fun i => d i ω) ∂P) =
          ∫ ω', ageStandardizedIncidenceRate w Y' (fun i => d' i ω') ∂P') ∧
      ((∀ i, rate i ≤ rate' i) →
        (∫ ω, ageStandardizedIncidenceRate w Y (fun i => d i ω) ∂P) ≤
          ∫ ω', ageStandardizedIncidenceRate w Y' (fun i => d' i ω') ∂P'))

end WantedExt.Biology.DirectAgeStandardizedIncidenceWanted
