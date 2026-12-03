/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.LogAbundance
import MathlibExt.Probability.Distributions.StudentCoefficient
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-! # Checks for the per-feature log-abundance model -/

public section

open Domains.Biology.Omics.LogAbundance MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace DomainsTest.Biology.Omics.LogAbundance

-- Two samples of different library size. The first feature has proportions 0 and 1/2.
private def counts (s f : Bool) : ℝ≥0 := if s then 3 else if f then 2 else 0

-- The prevalence comparison is strict: the first column is present in exactly half the samples.
-- After removing it, the retained second column has relative abundance 1 rather than 1/2 in
-- the second sample. These use the same two-column fixture as the response tests below.
private noncomputable def keep := retainedFeatures counts (by decide) 0 0
  (⟨1 / 2, by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1)

private theorem keep_eq : keep = {true} := by
  ext f
  cases f <;> norm_num [keep, retainedFeatures, counts, Fintype.sum_bool,
    MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Finset.filter_insert,
    Finset.filter_singleton]

private theorem retainedRelative (A : Finset Bool) (ha : A = {true}) :
    ∃ h : 0 < ∑ f : A, counts true f, relative (fun f : A => counts true f) h
      ⟨true, by simp [ha]⟩ = 1 := by
  subst A
  have hpos : 0 < ∑ f : ({true} : Finset Bool), counts true f := by simp [counts]
  exact ⟨hpos, by simp [relative, counts]⟩

example : ∃ h : 0 < ∑ f : keep, counts true f, relative (fun f : keep => counts true f) h
    ⟨true, by simp [keep_eq]⟩ = 1 := retainedRelative keep keep_eq

-- Constant raw values pass positive prevalence but fail the strict SD > 0 filter.
example : retainedFeatures (fun _ _ : Bool => (7 : ℝ≥0)) (by decide) 0 0 ⟨0, by norm_num⟩ = ∅ := by
  ext f
  norm_num [retainedFeatures, MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.sum_bool]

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

-- A direct incidence probe distinguishes a site from another site and a subject from another
-- subject, even though their columns belong to the same random-effect vector.
example : model.incidence 2 (.inl 1) = 1 ∧ model.incidence 2 (.inl 0) = 0 ∧
    model.incidence 2 (.inr true) = 1 ∧ model.incidence 2 (.inr false) = 0 := by
  norm_num [FeatureModel.incidence, model]

example (u : EuclideanSpace ℝ (Fin 3 ⊕ Bool) × EuclideanSpace ℝ (Fin 4)) :
    model.response 2 u = 14 + (u.1 (.inl 1) + u.1 (.inr true)) + u.2 2 := by
  rw [model.response_apply, show model.subject 2 = 1 by decide, show model.site 2 = true by decide]
  norm_num [FeatureModel.fixed, model, Fin.sum_univ_one]

example : model.fixed 2 = 14 := by norm_num [FeatureModel.fixed, model, Fin.sum_univ_one]
example : covariance (model.response 0) (model.response 0) model.noiseLaw = 15 := by
  rw [model.covariance_response]; norm_num [FeatureModel.marginalCov_apply, model]
example : covariance (model.response 0) (model.response 1) model.noiseLaw = 8 := by
  rw [model.covariance_response]; norm_num [FeatureModel.marginalCov_apply, model]
example : covariance (model.response 0) (model.response 2) model.noiseLaw = 5 := by
  rw [model.covariance_response]; norm_num [FeatureModel.marginalCov_apply, model]
example : covariance (model.response 0) (model.response 3) model.noiseLaw = 0 := by
  rw [model.covariance_response]; norm_num [FeatureModel.marginalCov_apply, model]

-- The complementary sharing pattern need not occur in the four-row fixture: if sites differ,
-- sharing just the subject still contributes exactly its variance.
/-- A subject-only off-diagonal covariance in a crossed design. -/
theorem subjectOnly_covariance (M : FeatureModel (Fin 2) Bool Bool Unit)
    (hs : M.subject 0 = M.subject 1) (hl : M.site 0 ≠ M.site 1) :
    covariance (M.response 0) (M.response 1) M.noiseLaw = (M.subjectVar : ℝ) := by
  rw [M.covariance_response, M.marginalCov_apply]
  simp [hs, hl]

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
    fun u => 3 + u.2 () := by
  simpa [FeatureModel.fixed, crossSection] using crossSection.response_no_random rfl rfl ()

example : crossSection.marginalCov = 1 := crossSection.marginalCov_no_random rfl rfl rfl

-- The response law still makes sense at zero residual variance. If all variances vanish,
-- the nonempty sample covariance is singular and does not meet the fit's positivity hypothesis.
private def noiseless := {crossSection with errorVar := 0}

example : noiseless.marginalCov = 0 := by
  ext s t
  simp [FeatureModel.marginalCov_apply, noiseless, crossSection]

example : ¬ noiseless.marginalCov.PosDef := by
  intro h
  have hd : 0 < noiseless.marginalCov () () := h.diag_pos
  simp [FeatureModel.marginalCov_apply, noiseless, crossSection] at hd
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

-- Three observations with x = (-1, 0, 1) and y = (-1, sqrt 3, 1). The slope is one, the
-- residual sum of squares is two, and the slope entry of the inverse Gram matrix is 1/2.
-- Thus the standard error supplied to the reference test is one with one residual degree
-- of freedom. The fitted intercept differs from the slope.
private def lineModel : FeatureModel (Fin 3) Unit Unit Unit where
  subject _ := ()
  site _ := ()
  design s _ := (s.val : ℝ) - 1
  intercept := 0
  slope _ := 0
  subjectVar := 0
  siteVar := 0
  errorVar := 1

private def designDiag (i : Option Unit) : ℝ := i.elim 3 (fun _ => 2)

private theorem lineGram : lineModel.fixedDesignᵀ * lineModel.fixedDesign =
    Matrix.diagonal designDiag := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, FeatureModel.fixedDesign,
      designDiag, lineModel]

private theorem lineGramUnit : IsUnit (lineModel.fixedDesignᵀ * lineModel.marginalCov⁻¹ *
    lineModel.fixedDesign) := by
  rw [lineModel.marginalCov_no_random rfl rfl rfl, inv_one, Matrix.mul_one, lineGram,
    Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  cases i <;> norm_num [designDiag, isUnit_iff_ne_zero]

private noncomputable def yLine (s : Fin 3) : ℝ :=
  if s = 0 then -1 else if s = 1 then Real.sqrt 3 else 1

private theorem fittedSlope : lineModel.fit
    (by rw [lineModel.marginalCov_no_random rfl rfl rfl]; exact .one) lineGramUnit yLine
    (some ()) = 1 := by
  let d := designDiag
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    cases i <;> norm_num [d, designDiag]
  rw [FeatureModel.fit, MathlibExt.Probability.Statistics.GeneralizedLeastSquares.glsMatrix,
    lineModel.marginalCov_no_random rfl rfl rfl, inv_one, Matrix.mul_one, Matrix.mul_one,
    lineGram, hinv]
  rw [← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, FeatureModel.fixedDesign,
    Matrix.diagonal_apply, lineModel, designDiag, d, yLine]

example : (studentTwoSidedPValue (lineModel.fit
    (by rw [lineModel.marginalCov_no_random rfl rfl rfl]; exact .one) lineGramUnit yLine
    (some ())) 1 1 one_pos one_pos : ℝ) = 1/2 := by
  rw [fittedSlope]
  exact studentTwoSidedPValue_unit

end DomainsTest.Biology.Omics.LogAbundance
