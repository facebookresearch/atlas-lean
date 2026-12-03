/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Domains.Biology.Demography.LifeTable

import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Direct age-standardized incidence rate

Partition a population into a finite type `ι` of age groups. In group `i` let `d i` be the number
of incident cases and `Y i > 0` the person-years at risk, so that the age-specific incidence rate
is `d i / Y i`, and let `w i ≥ 0` with `∑ i, w i = 1` be the age distribution of a fixed standard
population, such as the world standard population. The directly age-standardized rate is the
directly standardized rate (`MathlibExt.Biology.Demography.LifeTable.directlyStandardizedRate`)
of the age-specific rates under the standard sizes `w i`,

`ASR = directlyStandardizedRate w (fun i => d i / Y i)`,

which is the weighted sum `∑ i, w i * (d i / Y i)`, as the standard sizes sum to `1`. Rates are
usually reported per `10 ^ 5` or `10 ^ 6` person-years; the results below are stated per
person-year.

## Model

The case counts are random variables `d i : Ω → ℕ` on a probability space `(Ω, P)`. The
person-years `Y i` and the true age-specific incidence rates `r i` are nonnegative reals (`ℝ≥0`),
with `Y i > 0`. The counts are independent, and `d i` has the Poisson law of mean `r i * Y i`
(`ProbabilityTheory.poissonMeasure`). The ASR and the plug-in variance estimator
`∑ i, w i ^ 2 * d i / Y i ^ 2` are then real random variables.

## Main results

* `directlyStandardizedRate_poisson`: the ASR is the weighted sum of the age-specific rates; it is
  an unbiased estimator of `∑ i, w i * r i`, the crude rate of the standard population under the
  rates `r`; its variance is `∑ i, w i ^ 2 * r i / Y i`, which the plug-in variance estimator
  estimates without bias; two populations with the same true age-specific rates have the same
  expected ASR, whatever their person-years, and the expected ASR is monotone in the true rates.

Only the variance uses the independence of the counts, so the counts of the second population
in the comparisons need not be independent.

## References

* E. Steliarova-Foucher, M. Colombet, L. A. G. Ries et al., International incidence of childhood
  cancer, 2001–10: a population-based registry study, The Lancet Oncology 18 (2017), 719–731,
  "Statistical analysis": age-specific rates as cases over person-years, and standardized rates as
  the weighted average of the age-specific rates with the weights of the world standard
  population.
* GBD 2017 Inflammatory Bowel Disease Collaborators, The global, regional, and national burden of
  inflammatory bowel disease in 195 countries and territories, 1990–2017, The Lancet
  Gastroenterology and Hepatology 5 (2020), 17–30, Methods: rates age-standardized to the GBD
  world population.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.AgeStandardizedIncidenceRate

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Demography.LifeTable
open scoped NNReal

universe u v

variable {ι : Type u} {Ω : Type v} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A Poisson count, cast to `ℝ`, has its law's mean. -/
private lemma integral_natCast_of_hasLaw {X : Ω → ℕ} {m : ℝ≥0}
    (hX : HasLaw X (poissonMeasure m) P) : ∫ ω, (X ω : ℝ) ∂P = m := by
  have h := hX.integral_comp (f := fun n : ℕ => (n : ℝ)) Measurable.of_discrete.aestronglyMeasurable
  rw [integral_natCast_poissonMeasure] at h
  exact h

/-- A Poisson count, cast to `ℝ`, is integrable. -/
private lemma integrable_natCast_of_hasLaw {X : Ω → ℕ} {m : ℝ≥0}
    (hX : HasLaw X (poissonMeasure m) P) : Integrable (fun ω => (X ω : ℝ)) P :=
  hX.integrable_comp (integrable_natCast_poissonMeasure m)

/-- A Poisson count, cast to `ℝ`, is square-integrable. -/
private lemma memLp_natCast_of_hasLaw {X : Ω → ℕ} {m : ℝ≥0}
    (hX : HasLaw X (poissonMeasure m) P) : MemLp (fun ω => (X ω : ℝ)) 2 P :=
  hX.memLp_comp ((memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
    (integrable_natCast_sq_poissonMeasure m))

/-- A Poisson count, cast to `ℝ`, has its law's mean as variance. -/
private lemma variance_natCast_of_hasLaw {X : Ω → ℕ} {m : ℝ≥0}
    (hX : HasLaw X (poissonMeasure m) P) : Var[fun ω => (X ω : ℝ); P] = m := by
  have h := variance_map (μ := P) (X := fun n : ℕ => (n : ℝ)) (Y := X)
    (hX.map_eq ▸ Measurable.of_discrete.aemeasurable) hX.aemeasurable
  rw [hX.map_eq, variance_natCast_poissonMeasure] at h
  rw [h]
  rfl

/-- With standard sizes summing to `1`, the directly standardized rate is the weighted sum. -/
private lemma directlyStandardizedRate_eq_sum {w : ι → ℝ} (hw1 : ∑ i, w i = 1) (x : ι → ℝ) :
    directlyStandardizedRate w x = ∑ i, w i * x i := by
  rw [directlyStandardizedRate_eq_crudeRate, crudeRate_eq_sum_mul_div, hw1, div_one]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The directly standardized rate of counts over person-years, as a sum of scaled counts. -/
private lemma directlyStandardizedRate_div_eq_sum {w : ι → ℝ} (hw1 : ∑ i, w i = 1)
    (Y : ι → ℝ≥0) (d : ι → Ω → ℕ) :
    (fun ω => directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i)) =
      ∑ i, fun ω => w i / Y i * (d i ω : ℝ) := by
  funext ω
  rw [directlyStandardizedRate_eq_sum hw1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The directly standardized rate of Poisson counts over person-years is square-integrable. -/
private lemma memLp_directlyStandardizedRate {w : ι → ℝ} (hw1 : ∑ i, w i = 1)
    {Y r : ι → ℝ≥0} {d : ι → Ω → ℕ} (hd : ∀ i, HasLaw (d i) (poissonMeasure (r i * Y i)) P) :
    MemLp (fun ω => directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i)) 2 P := by
  rw [directlyStandardizedRate_div_eq_sum hw1]
  exact memLp_finsetSum' _ fun i _ => (memLp_natCast_of_hasLaw (hd i)).const_mul _

/-- The expected directly standardized rate of Poisson counts over person-years; independence is
not needed. -/
private lemma integral_directlyStandardizedRate {w : ι → ℝ} (hw1 : ∑ i, w i = 1)
    {Y r : ι → ℝ≥0} (hY : ∀ i, 0 < Y i) {d : ι → Ω → ℕ}
    (hd : ∀ i, HasLaw (d i) (poissonMeasure (r i * Y i)) P) :
    ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i) ∂P = ∑ i, w i * r i := by
  simp_rw [directlyStandardizedRate_eq_sum hw1]
  rw [integral_finsetSum _ fun i _ =>
    ((integrable_natCast_of_hasLaw (hd i)).div_const _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_div, integral_natCast_of_hasLaw (hd i), NNReal.coe_mul,
    mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.2 (hY i).ne')]

/-- The variance of the directly standardized rate of independent Poisson counts over
person-years. -/
private lemma variance_directlyStandardizedRate {w : ι → ℝ} (hw1 : ∑ i, w i = 1)
    {Y r : ι → ℝ≥0} (hY : ∀ i, 0 < Y i) {d : ι → Ω → ℕ} (hind : iIndepFun d P)
    (hd : ∀ i, HasLaw (d i) (poissonMeasure (r i * Y i)) P) :
    Var[fun ω => directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i); P] =
      ∑ i, w i ^ 2 * r i / Y i := by
  rw [directlyStandardizedRate_div_eq_sum hw1,
    IndepFun.variance_sum (fun i _ => (memLp_natCast_of_hasLaw (hd i)).const_mul _)
    fun i _ j _ hij => (hind.indepFun hij).comp (φ := fun n : ℕ => w i / Y i * (n : ℝ))
      (ψ := fun n : ℕ => w j / Y j * (n : ℝ)) Measurable.of_discrete Measurable.of_discrete]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [variance_const_mul, variance_natCast_of_hasLaw (hd i), NNReal.coe_mul]
  have hYi : (Y i : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hY i).ne'
  field_simp

/-- The plug-in variance estimator of Poisson counts over person-years is integrable. -/
private lemma integrable_varianceEstimate {w : ι → ℝ} {Y r : ι → ℝ≥0} {d : ι → Ω → ℕ}
    (hd : ∀ i, HasLaw (d i) (poissonMeasure (r i * Y i)) P) :
    Integrable (fun ω => ∑ i, w i ^ 2 * (d i ω : ℝ) / (Y i : ℝ) ^ 2) P :=
  integrable_finsetSum _ fun i _ => ((integrable_natCast_of_hasLaw (hd i)).const_mul _).div_const _

/-- The expected plug-in variance estimator of Poisson counts over person-years. -/
private lemma integral_varianceEstimate {w : ι → ℝ} {Y r : ι → ℝ≥0} (hY : ∀ i, 0 < Y i)
    {d : ι → Ω → ℕ} (hd : ∀ i, HasLaw (d i) (poissonMeasure (r i * Y i)) P) :
    ∫ ω, ∑ i, w i ^ 2 * (d i ω : ℝ) / (Y i : ℝ) ^ 2 ∂P = ∑ i, w i ^ 2 * r i / Y i := by
  rw [integral_finsetSum _ fun i _ =>
    ((integrable_natCast_of_hasLaw (hd i)).const_mul _).div_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_div, integral_const_mul, integral_natCast_of_hasLaw (hd i), NNReal.coe_mul]
  have hYi : (Y i : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hY i).ne'
  field_simp

/-- **The direct age-standardized incidence rate under independent Poisson counts.** Let `ι` be a
finite type of age groups and `w i ≥ 0`, with `∑ i, w i = 1`, the age distribution of a standard
population. In a study population, let `Y i > 0` be the person-years at risk and `r i ≥ 0` the
true incidence rate of age group `i`, and, on a probability space `(Ω, P)`, let the numbers of
incident cases `d i`, with values in `ℕ`, be independent, `d i` having the Poisson law of mean
`r i * Y i`. The directly age-standardized rate is the directly standardized rate of the
age-specific rates `d i / Y i` under the standard sizes `w i`, the random variable
`ASR = directlyStandardizedRate w (fun i => d i / Y i)`. Write `E[X] = ∫ X ∂P` and `Var(X)` for
the expectation and the variance under `P`. Then:

* for every outcome, `ASR = ∑ i, w i * (d i / Y i)`;
* the ASR is square-integrable;
* `E[ASR] = ∑ i, w i * r i`: the ASR is an unbiased estimator of `∑ i, w i * r i`, which is
  `crudeRate w r`, the crude rate that the standard population would have under the rates `r`;
* `Var(ASR) = ∑ i, w i ^ 2 * r i / Y i`;
* the plug-in variance estimator `∑ i, w i ^ 2 * d i / Y i ^ 2` is integrable and has expectation
  `Var(ASR)`: it is an unbiased estimator of the variance;
* let a second population have person-years `Y' i > 0` and true incidence rates `r' i ≥ 0`, and,
  on a probability space `(Ω', P')` with `Ω'` in the universe of `Ω`, numbers of cases `d' i`
  with values in `ℕ`, `d' i` having the Poisson law of mean `r' i * Y' i` (they need not be
  independent), and let `ASR' = directlyStandardizedRate w (fun i => d' i / Y' i)` be its rate
  standardized to the same standard. If `r' = r`, then `E[ASR'] = E[ASR]` (the expectation of
  `ASR'` under `P'`), whatever the person-years `Y` and `Y'`, that is, whatever the age
  structures of the two populations; if `r i ≤ r' i` for every `i`, then `E[ASR] ≤ E[ASR']`.

The standardized rate is that of E. Steliarova-Foucher, M. Colombet, L. A. G. Ries et al., The
Lancet Oncology 18 (2017), 719–731, "Statistical analysis": the weighted average of the
age-specific rates, cases over person-years, with the weights of the world standard population. -/
theorem directlyStandardizedRate_poisson [IsProbabilityMeasure P] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {Y r : ι → ℝ≥0} (hY : ∀ i, 0 < Y i)
    {d : ι → Ω → ℕ} (hind : iIndepFun d P)
    (hd : ∀ i, HasLaw (d i) (poissonMeasure (r i * Y i)) P) :
    (∀ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i) =
      ∑ i, w i * ((d i ω : ℝ) / Y i)) ∧
    MemLp (fun ω => directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i)) 2 P ∧
    ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i) ∂P = ∑ i, w i * r i ∧
    crudeRate w (fun i => (r i : ℝ)) = ∑ i, w i * r i ∧
    Var[fun ω => directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i); P] =
      ∑ i, w i ^ 2 * r i / Y i ∧
    Integrable (fun ω => ∑ i, w i ^ 2 * (d i ω : ℝ) / (Y i : ℝ) ^ 2) P ∧
    ∫ ω, ∑ i, w i ^ 2 * (d i ω : ℝ) / (Y i : ℝ) ^ 2 ∂P =
      Var[fun ω => directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i); P] ∧
    ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (Y' r' : ι → ℝ≥0) (d' : ι → Ω' → ℕ), (∀ i, 0 < Y' i) →
      (∀ i, HasLaw (d' i) (poissonMeasure (r' i * Y' i)) P') →
      (r' = r → ∫ ω, directlyStandardizedRate w (fun i => (d' i ω : ℝ) / Y' i) ∂P' =
        ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i) ∂P) ∧
      ((∀ i, r i ≤ r' i) → ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i) ∂P ≤
        ∫ ω, directlyStandardizedRate w (fun i => (d' i ω : ℝ) / Y' i) ∂P') := by
  have hmean := integral_directlyStandardizedRate hw1 hY hd
  have hvar := variance_directlyStandardizedRate hw1 hY hind hd
  refine ⟨fun ω => directlyStandardizedRate_eq_sum hw1 _, memLp_directlyStandardizedRate hw1 hd,
    hmean, ?_, hvar, integrable_varianceEstimate hd,
    (integral_varianceEstimate hY hd).trans hvar.symm, ?_⟩
  · rw [crudeRate_eq_sum_mul_div, hw1, div_one]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro Ω' _ P' _ Y' r' d' hY' hd'
    have hmean' := integral_directlyStandardizedRate hw1 hY' hd'
    refine ⟨fun hr => by rw [hmean', hmean, hr], fun hr => ?_⟩
    rw [hmean, hmean']
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hr i) (hw i)

end Domains.Biology.Epidemiology.AgeStandardizedIncidenceRate
