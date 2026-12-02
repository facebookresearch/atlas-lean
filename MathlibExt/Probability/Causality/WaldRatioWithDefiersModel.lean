/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.PotentialOutcomes
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A finite instrumental-variable model with defiers

On `Bool × Fin 3`, the first coordinate is a fair instrument independent of the second, which
labels compliers, defiers and never-takers with probabilities `1/2`, `1/4` and `1/4`. The untreated
outcome is zero. The treated outcomes in the three strata are `1`, `-1` and `0`, respectively.

## References

* ATLAS, "A defier model in which the Wald ratio is not the complier effect",
  the three-stratum example.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MathlibExt.Biology.StatisticalGenetics.MendelianRandomization.PotentialOutcomes

private noncomputable def instrumentPMF : PMF Bool :=
  PMF.ofFintype (fun _ => ↑(1 / 2 : ℝ≥0)) (by
    simp only [Fintype.sum_bool, ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
    norm_num)

private noncomputable def stratumPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ↑(if i = 0 then (1 / 2 : ℝ≥0) else 1 / 4)) (by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← ENNReal.coe_add,
      ← ENNReal.coe_one, ENNReal.coe_inj]
    norm_num)

/-- **Defier example law.** The product of a fair law on `Bool` and the law on `Fin 3`
with masses `1/2`, `1/4`, `1/4` in index order. -/
noncomputable def defierLaw : Measure (Bool × Fin 3) :=
  instrumentPMF.toMeasure.prod stratumPMF.toMeasure

/-- **Defier example probability space.** The product law has total mass one. -/
instance defierLaw_isProbabilityMeasure : IsProbabilityMeasure defierLaw :=
  inferInstanceAs (IsProbabilityMeasure (instrumentPMF.toMeasure.prod stratumPMF.toMeasure))

/-- **Defier example.** The instrument is the first coordinate. In strata `0`, `1` and `2`,
the potential treatments `(D(0), D(1))` are `(0, 1)`, `(1, 0)` and `(0, 0)`, respectively.
The untreated outcome is `0` in every stratum and the treated outcome is `1`, `-1` or `0`,
respectively, at either instrument value. -/
noncomputable def defierModel : PotentialOutcomes (Bool × Fin 3) where
  instrument := Prod.fst
  treatment := fun z ω => if ω.2 = 0 then z else if ω.2 = 1 then !z else false
  outcome := fun _ d ω => if d then (if ω.2 = 0 then 1 else if ω.2 = 1 then -1 else 0) else 0
  measurable_instrument := measurable_fst
  measurable_treatment := fun _ => measurable_of_countable _
  measurable_outcome := fun _ _ => measurable_of_countable _

private theorem instrumentPMF_singleton (z : Bool) :
    instrumentPMF.toMeasure {z} = ↑(1 / 2 : ℝ≥0) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [instrumentPMF]

private theorem stratumPMF_singleton (i : Fin 3) :
    stratumPMF.toMeasure {i} = ↑(if i = 0 then (1 / 2 : ℝ≥0) else 1 / 4) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [stratumPMF]

/-- **Instrument-arm event.** Arm `z` consists of the three points with first coordinate `z`. -/
theorem defierModel_arm (z : Bool) :
    defierModel.instrument ⁻¹' {z} = {z} ×ˢ (univ : Set (Fin 3)) := by
  ext ω
  simp [defierModel]

/-- **Defier example atom masses.** Each complier atom has mass `1/4`, and each defier or
never-taker atom has mass `1/8`, in either arm. -/
theorem defierLaw_singleton (z : Bool) (i : Fin 3) :
    defierLaw {(z, i)} = ↑(if i = 0 then (1 / 4 : ℝ≥0) else 1 / 8) := by
  rw [← singleton_prod_singleton, defierLaw, Measure.prod_prod,
    instrumentPMF_singleton, stratumPMF_singleton, ← ENNReal.coe_mul]
  split_ifs <;> norm_num

/-- **Defier example instrument probabilities.** Each arm has probability `1/2`. -/
theorem defierLaw_arm (z : Bool) :
    defierLaw (defierModel.instrument ⁻¹' {z}) = ↑(1 / 2 : ℝ≥0) := by
  rw [defierModel_arm, defierLaw, Measure.prod_prod, measure_univ, mul_one,
    instrumentPMF_singleton]

/-- **Defier example stratum probabilities.** The complier stratum has mass `1/2`; the defier
and never-taker strata each have mass `1/4`. -/
theorem defierLaw_stratum (i : Fin 3) :
    defierLaw ((univ : Set Bool) ×ˢ {i}) = ↑(if i = 0 then (1 / 2 : ℝ≥0) else 1 / 4) := by
  rw [defierLaw, Measure.prod_prod, measure_univ, one_mul, stratumPMF_singleton]

/-- **Defier example independence.** The instrument is independent of the joint vector of
potential treatments and outcomes. -/
theorem defierModel_independence : defierModel.Independence defierLaw := by
  exact indepFun_prod (μ := instrumentPMF.toMeasure) (ν := stratumPMF.toMeasure) (X := id)
    (Y := fun i : Fin 3 =>
      (fun z => defierModel.treatment z (false, i),
       fun z d => defierModel.outcome z d (false, i)))
    measurable_id (measurable_of_countable _)

/-- **Defier example compliers.** The complier set consists precisely of the points in
stratum `0`. -/
theorem defierModel_compliers : defierModel.compliers = (univ : Set Bool) ×ˢ {(0 : Fin 3)} := by
  ext ⟨z, i⟩
  fin_cases i <;> simp [defierModel, compliers, type, complianceType]

/-- **Defier example potential treatments and outcomes.** At either instrument value `z`,
strata `0`, `1` and `2` take potential treatments `z`, `!z` and `false`, respectively.
At either assignment, the treated outcomes are `1`, `-1` and `0`, and untreated outcomes are `0`. -/
theorem defierModel_potentials (a z d : Bool) (i : Fin 3) :
    defierModel.treatment z (a, i) = (![z, !z, false] : Fin 3 → Bool) i ∧
    defierModel.outcome z d (a, i) = (if d then (![1, -1, 0] : Fin 3 → ℝ) i else 0) := by
  fin_cases i <;> simp [defierModel]

/-- **Defier example observed values.** Treatment is taken only at `(true, 0)` and
`(false, 1)`. The observed outcome is `1` and `-1` at these two points, respectively, and `0`
elsewhere. -/
theorem defierModel_observed (z : Bool) (i : Fin 3) :
    defierModel.treated (z, i) = (if (z, i) = (true, 0) ∨ (z, i) = (false, 1) then 1 else 0) ∧
    defierModel.observedOutcome (z, i) =
      (if (z, i) = (true, 0) then 1 else if (z, i) = (false, 1) then -1 else 0) := by
  cases z <;> fin_cases i <;> simp [defierModel, treated, observedTreatment, observedOutcome]

/-- **Defier example arm means.** Conditioning on arm `z` fixes the first coordinate while
leaving the stratum probabilities `1/2`, `1/4`, `1/4` unchanged. This computes the mean of any
real-valued function on the six points. -/
theorem defierModel_armMean (f : Bool × Fin 3 → ℝ) (z : Bool) :
    defierModel.armMean defierLaw f z = f (z, 0) / 2 + f (z, 1) / 4 + f (z, 2) / 4 := by
  have hcond : defierLaw[|defierModel.instrument ⁻¹' {z}] =
      (Measure.dirac z).prod stratumPMF.toMeasure := by
    rw [ProbabilityTheory.cond, defierModel_arm, defierLaw, Measure.prod_prod, measure_univ,
      mul_one, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
      ← Measure.prod_smul_left, smul_smul,
      ENNReal.inv_mul_cancel (by rw [instrumentPMF_singleton]; norm_num)
        (measure_ne_top _ _), one_smul]
  rw [armMean, hcond, integral_prod _ Integrable.of_finite, integral_dirac,
    PMF.integral_eq_sum]
  simp [Fin.sum_univ_succ, stratumPMF, smul_eq_mul]
  ring

/-- **Wald estimand as a ratio of weighted arm contrasts.** For the six-point defier model,
the Wald estimand is the observed-outcome contrast divided by the treated-rate contrast,
using the weights `1/2`, `1/4`, and `1/4` for the three points in each arm and subtracting
arm `false` from arm `true`. -/
theorem defierModel_waldEstimand_eq_armSums :
    let mean (f : Bool × Fin 3 → ℝ) (z : Bool) :=
      f (z, 0) / 2 + f (z, 1) / 4 + f (z, 2) / 4
    defierModel.waldEstimand defierLaw =
      (mean defierModel.observedOutcome true - mean defierModel.observedOutcome false) /
        (mean defierModel.treated true - mean defierModel.treated false) := by
  simp only [waldEstimand, defierModel_armMean]

end MathlibExt.Biology.StatisticalGenetics.MendelianRandomization.PotentialOutcomes
