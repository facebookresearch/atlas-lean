/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.StudentT

/-! # Two-sided Student reference tests for an estimated coefficient -/

@[expose] public section

namespace ProbabilityTheory
open MeasureTheory

/-- Two-sided nominal t-test of a zero slope from an estimable coefficient's fitted estimate,
positive standard error and positive denominator degrees of freedom. The Student reference
variable is `Z / sqrt(U / df)`, with independent standard normal `Z` and chi-square `U`
(gamma shape `df / 2`, rate `1 / 2`). Allowing **real** degrees of freedom accommodates the
mixed fit's approximate reference test; this does not assert an exact sampling law. -/
noncomputable def studentTwoSidedPValue (estimate se df : ℝ) (_ : 0 < se) (hdf : 0 < df) :
    Set.Icc (0 : ℝ) 1 := by
  letI : IsProbabilityMeasure (gammaMeasure (df / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  exact ⟨((gaussianReal 0 1).prod (gammaMeasure (df / 2) (1 / 2))).real
    {zu | |estimate / se| ≤ |zu.1 / Real.sqrt (zu.2 / df)|}, measureReal_nonneg, measureReal_le_one⟩

/-- A fitted coefficient equal to its null value has two-sided p-value one. -/
theorem studentTwoSidedPValue_zero (se df : ℝ) (hse : 0 < se) (hdf : 0 < df) :
    (studentTwoSidedPValue 0 se df hse hdf : ℝ) = 1 := by
  let _ : IsProbabilityMeasure (gammaMeasure (df / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  simpa only [studentTwoSidedPValue, zero_div, abs_zero, abs_nonneg, Set.ofPred_true] using
    (probReal_univ (μ := (gaussianReal 0 1).prod (gammaMeasure (df / 2) (1 / 2))))

-- At one degree of freedom the reference denominator is |W| for an independent standard
-- normal W. Thus the two-sided tail at 1 is P(|Z| ≥ |W|) = 1/2 by swapping the coordinates;
-- ties and zero denominators are null, not special numerical conventions.
private theorem unitStudentTail : ((gaussianReal 0 1).prod (gammaMeasure (1 / 2) (1 / 2))).real
    {v | (1 : ℝ) ≤ |v.1 / Real.sqrt v.2|} = 1 / 2 := by
  let g := gaussianReal 0 1
  let P := g.prod g
  let E : Set (ℝ × ℝ) := {z | |z.2| ≤ |z.1|}
  have hm₁ : Measurable (fun z : ℝ × ℝ => |z.1|) := by fun_prop
  have hm₂ : Measurable (fun z : ℝ × ℝ => |z.2|) := by fun_prop
  have hE : MeasurableSet E := measurableSet_le hm₂ hm₁
  let _ : NullSingletonClass g := nullSingletonClass_gaussianReal one_ne_zero
  have hne : ∀ᵐ z ∂P, |z.1| ≠ |z.2| := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm₁ hm₂).compl).2
    filter_upwards [] with x
    filter_upwards [g.ae_ne x, g.ae_ne (-x)] with y hxy hneg
    intro heq
    rcases abs_eq_abs.mp heq with h | h
    · exact hxy h.symm
    · exact hneg (by linarith)
  have hswap : P.real E = P.real Eᶜ := by
    calc
      P.real E = (P.map Prod.swap).real E := by rw [Measure.prod_swap]
      _ = P.real (Prod.swap ⁻¹' E) := map_measureReal_apply measurable_swap hE
      _ = P.real Eᶜ := by
        apply measureReal_congr
        filter_upwards [hne] with z hz
        change |z.1| ≤ |z.2| ↔ ¬ |z.2| ≤ |z.1|
        exact ⟨fun h => not_le.mpr (lt_of_le_of_ne h hz), fun h => (lt_of_not_ge h).le⟩
  have hhalf : P.real E = 1/2 := by
    have h := measureReal_add_measureReal_compl (μ := P) hE
    rw [probReal_univ, ← hswap] at h
    linarith
  let A : Set (ℝ × ℝ) := {v | (1 : ℝ) ≤ |v.1 / Real.sqrt v.2|}
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  let T : ℝ × ℝ → ℝ × ℝ := Prod.map id (fun x => x^2)
  have hmap : g.prod (gammaMeasure (1/2) (1/2)) = P.map T := by
    have h := Measure.map_prod_map g g measurable_id
      (show Measurable (fun x : ℝ => x^2) by fun_prop)
    simpa [g, P, T, gaussianReal_map_sq, chiSquareMeasure] using h
  change (g.prod (gammaMeasure (1 / 2) (1 / 2))).real A = 1 / 2
  rw [hmap, map_measureReal_apply (by dsimp [T]; fun_prop) hA, ← hhalf]
  apply measureReal_congr
  have hw : ∀ᵐ z ∂P, z.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := g) (ν := g)).ae (g.ae_ne 0)
  filter_upwards [hw] with z hz
  change (1 : ℝ) ≤ |z.1 / Real.sqrt (z.2 ^ 2)| ↔ |z.2| ≤ |z.1|
  simp [Real.sqrt_sq_eq_abs, abs_div, le_div_iff₀ (abs_pos.mpr hz)]

/-- At positive integral degrees of freedom the real-degrees-of-freedom reference tail is
exactly the tail of the repository's `studentTMeasure`. No sampling law for the estimator is
assumed. -/
theorem studentTwoSidedPValue_nat (estimate se : ℝ) (hse : 0 < se) {k : ℕ} (hk : 0 < k) :
    (studentTwoSidedPValue estimate se k hse (by exact_mod_cast hk) : ℝ) =
      (studentTMeasure k).real {t | |estimate / se| ≤ |t|} := by
  let _ : IsProbabilityMeasure (chiSquareMeasure k) := isProbabilityMeasure_chiSquareMeasure hk
  let P := (gaussianReal 0 1).prod (chiSquareMeasure k)
  have hz : HasLaw Prod.fst (gaussianReal 0 1) P := measurePreserving_fst.hasLaw
  have hv : HasLaw Prod.snd (chiSquareMeasure k) P := measurePreserving_snd.hasLaw
  have hi : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  rw [← map_div_sqrt_chiSquare_eq_studentT hk hz hv hi,
    map_measureReal_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop))]
  rfl

/-- The two-sided nominal p-value at a unit t statistic and one degree of freedom is one half. -/
theorem studentTwoSidedPValue_unit : (studentTwoSidedPValue 1 1 1 one_pos one_pos : ℝ) = 1 / 2 := by
  simpa only [studentTwoSidedPValue, div_one, abs_one] using unitStudentTail

end ProbabilityTheory
