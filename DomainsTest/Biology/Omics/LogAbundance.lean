/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.LogAbundance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-! # Checks for the per-feature log-abundance model -/

public section

open Domains.Biology.Omics.LogAbundance MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped NNReal

namespace DomainsTest.Biology.Omics.LogAbundance

-- Two samples of different library size. The first feature has proportions 0 and 1/2.
private def counts (s f : Bool) : ℝ≥0 := if s then 3 else if f then 2 else 0

private theorem totals (s : Bool) : 0 < ∑ f, counts s f := by
  cases s <;> norm_num [counts, Fintype.sum_bool]

example : (relative (counts true) (totals true) false : ℝ) = 1 / 2 := by
  norm_num [counts, relative, Fintype.sum_bool]

private theorem values :
    detectedValues (fun s => relative (counts s) (totals s) false) = {(1 / 2 : ℝ≥0)} := by
  ext v
  simp only [detectedValues, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨s, rfl⟩, hp⟩
    cases s
    · norm_num [relative, counts, Fintype.sum_bool] at hp
    · norm_num [relative, counts, Fintype.sum_bool]
  · rintro rfl
    exact ⟨⟨true, by norm_num [relative, counts, Fintype.sum_bool]⟩, by norm_num⟩

private theorem retained :
    (detectedValues fun s => relative (counts s) (totals s) false).Nonempty := by
  rw [values]
  exact Finset.singleton_nonempty _

-- Half the least positive is 1/4; the observed 1/2 remains 1/2, not 3/4.
example : observed counts totals false retained false = -2 := by
  unfold observed
  rw [logAbundance_of_zero _ retained (by norm_num [relative, counts, Fintype.sum_bool])]
  simp [values]
  norm_num

example : observed counts totals false retained true = -1 := by
  norm_num [observed, logAbundance, relative, counts, Fintype.sum_bool, Real.logb_div,
    Real.logb_inv]

-- No defined normalization for a zero-depth sample and no replacement for an absent feature.
example : ¬ 0 < ∑ _ : Bool, (0 : ℝ≥0) := by simp
example : ¬ (detectedValues fun _ : Bool => (0 : ℝ≥0)).Nonempty := by
  simp [detectedValues]

-- Two subjects share a site; two visits share a subject. The last visit is at a distinct site.
private def model : FeatureModel (Fin 4) (Fin 3) Bool (Fin 1) where
  subject s := if s < 2 then 0 else if s = 2 then 1 else 2
  site s := decide (s < 3)
  design s _ := s.val
  intercept := 10
  slope _ := 2
  subjectVar := 3
  siteVar := 5
  errorVar := 7

example : model.fixed 2 = 14 := by norm_num [FeatureModel.fixed, model, Fin.sum_univ_one]
example : covariance (model.response 0) (model.response 0) model.noiseLaw = 15 := by
  rw [model.covariance_response]; norm_num [FeatureModel.marginalCov, model]
example : covariance (model.response 0) (model.response 1) model.noiseLaw = 8 := by
  rw [model.covariance_response]; norm_num [FeatureModel.marginalCov, model]
example : covariance (model.response 0) (model.response 2) model.noiseLaw = 5 := by
  rw [model.covariance_response]; norm_num [FeatureModel.marginalCov, model]
example : covariance (model.response 0) (model.response 3) model.noiseLaw = 0 := by
  rw [model.covariance_response]; norm_num [FeatureModel.marginalCov, model]

private def crossSection : FeatureModel Unit Unit Unit (Fin 0) where
  subject := id
  site := id
  design _ := Fin.elim0
  intercept := 3
  slope := Fin.elim0
  subjectVar := 0
  siteVar := 0
  errorVar := 1

example : crossSection.response () =ᵐ[crossSection.noiseLaw]
    fun u => 3 + u (.inr (.inr ())) := by
  simpa [FeatureModel.fixed, crossSection] using crossSection.response_no_random rfl rfl ()

example : crossSection.marginalCov = 1 := crossSection.marginalCov_no_random rfl rfl rfl
-- A real input to the identified fit, not just a formal rank assumption: one sample, one
-- intercept, and identity covariance and Gram matrices. Its sole coefficient is the observation.
private theorem crossDesign : crossSection.fixedDesignᵀ * crossSection.marginalCov⁻¹ *
    crossSection.fixedDesign = 1 := by
  rw [crossSection.marginalCov_no_random rfl rfl rfl, inv_one, Matrix.mul_one]
  ext i j
  rw [Subsingleton.elim i none, Subsingleton.elim j none]
  simp [FeatureModel.fixedDesign, Matrix.mul_apply]

example : crossSection.fit (by rw [crossSection.marginalCov_no_random rfl rfl rfl]; exact .one)
    (by rw [crossDesign]; exact isUnit_one) (fun _ => 3) none = 3 := by
  have hy : crossSection.fixedDesign *ᵥ (fun _ => (3 : ℝ)) = fun _ => 3 := by
    ext s
    simp [Matrix.mulVec, dotProduct, FeatureModel.fixedDesign]
    rfl
  rw [← hy, FeatureModel.fit_mulVec]

example : ¬ model.coefficientNull 0 := by norm_num [FeatureModel.coefficientNull, model]
/-- A mixed-fit test need not round the denominator degrees of freedom to an integer. -/
theorem zeroEstimate_fractionalDF :
    (coefficientPValue 0 3 (7/2) (by norm_num) (by norm_num) : ℝ) = 1 :=
  coefficientPValue_zero _ _ _ _

private noncomputable def quarter : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩

-- Constant p-values equal to the level: inclusive BH selects the entire family. Strict
-- reporting selects nothing, even though each nominal p-value is on the boundary.
private theorem constantIndex {n : ℕ} (level : Set.Icc (0 : ℝ) 1) (hn : 0 < n) :
    bhIndex (m := n) level (fun _ => (level : ℝ)) = n := by
  apply le_antisymm (bhIndex_le _ _)
  apply le_bhIndex le_rfl
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [numBelow, hn']

example (i : Fin 2 × Fin 2) : i ∈ discoveries quarter (fun _ => quarter) := by
  rw [mem_discoveries]
  change (quarter : ℝ) ≤ quarter.val * (bhIndex (m := 4) quarter (fun _ => quarter.val) : ℝ) / 4
  rw [constantIndex quarter (by decide)]
  norm_num

example (i : Fin 2 × Fin 2) : i ∉ strictDiscoveries quarter (fun _ => quarter) := by
  classical
  intro hi
  obtain ⟨t, ht, htmem⟩ := (Finset.mem_filter.mp hi).2
  have h := (mem_discoveries t (fun _ : Fin 2 × Fin 2 => quarter) i).mp htmem
  have hk : (bhIndex (m := 4) t (fun _ => (quarter : ℝ)) : ℝ) ≤ 4 := by
    exact_mod_cast bhIndex_le (m := 4) t (fun _ => (quarter : ℝ))
  have hmul := mul_le_mul_of_nonneg_left hk t.2.1
  change (t : ℝ) < quarter at ht
  change (quarter : ℝ) ≤ t.val * _ / (4 : ℝ) at h
  linarith

-- The first feature alone is significant at 1/4. Pooling it with a second feature with
-- p-value one gives no rejections: 1/4 exceeds the first of the two critical values, 1/8.
private noncomputable def mixedP (i : Fin 2 × Fin 1) : Set.Icc (0 : ℝ) 1 :=
  if i.1 = 0 then quarter else ⟨1, by constructor <;> norm_num⟩

example : ((0, 0) : Fin 1 × Fin 1) ∈ discoveries quarter (fun _ => quarter) := by
  rw [mem_discoveries]
  change quarter.val ≤ quarter.val * (bhIndex (m := 1) quarter (fun _ => quarter.val) : ℝ) /
    ↑(1 * 1 : ℕ)
  rw [constantIndex quarter (by decide)]
  simp

private theorem mixedIndex : bhIndex (m := 2) quarter
    (fun j => (mixedP (finProdFinEquiv.symm j) : ℝ)) = 0 := by
  let p : Fin 2 → ℝ := fun j => (mixedP (finProdFinEquiv.symm j) : ℝ)
  have p0 : p 0 = 1 / 4 := rfl
  have p1 : p 1 = 1 := rfl
  let bound (k : ℕ) := quarter.val * k / ↑(2 : ℕ)
  have h1 : numBelow p (bound 1) = 0 := by
    have e : Finset.univ.filter (fun j => p j ≤ bound 1) = ∅ := by
      ext j; fin_cases j <;> norm_num [p0, p1, bound, quarter]
    exact congrArg Finset.card e
  have h2 : numBelow p (bound 2) = 1 := by
    have e : Finset.univ.filter (fun j => p j ≤ bound 2) = {0} := by
      ext j; fin_cases j <;> norm_num [p0, p1, bound, quarter]
    simp only [numBelow, e, Finset.card_singleton]
  change bhIndex quarter p = 0
  have h := bhIndex_le_numBelow quarter p
  have hk := bhIndex_le quarter p
  rcases (by omega : bhIndex quarter p = 0 ∨ bhIndex quarter p = 1 ∨ bhIndex quarter p = 2)
      with h0 | h0 | h0
  · exact h0
  · rw [h0, h1] at h; omega
  · rw [h0, h2] at h; omega

example : ((0, 0) : Fin 2 × Fin 1) ∉ discoveries quarter mixedP := by
  rw [mem_discoveries]
  change ¬ (quarter : ℝ) ≤ quarter.val * (bhIndex (m := 2) quarter _ : ℝ) / 2
  rw [mixedIndex]
  norm_num [quarter]

#print axioms sum_relative
#print axioms logAbundance_of_zero
#print axioms FeatureModel.coordinate_law
#print axioms FeatureModel.coordinates_independent
#print axioms FeatureModel.covariance_response
#print axioms FeatureModel.response_no_random
#print axioms FeatureModel.fit_mulVec
#print axioms FeatureModel.marginalCov_no_random
#print axioms coefficientPValue_zero
#print axioms mem_discoveries

end DomainsTest.Biology.Omics.LogAbundance
