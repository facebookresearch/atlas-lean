/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.BoxRiemannChangeOfVariables
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set MeasureTheory BoxIntegral Filter

private abbrev Line := Fin 1 → ℝ
private def B : Box (Fin 1) := ⟨fun _ => -1, fun _ => 1, fun _ => by norm_num⟩
private abbrev K := Box.Icc B
private def reflection : Line ≃L[ℝ] Line := ContinuousLinearEquiv.neg ℝ (M := Line)
private abbrev A : Line →L[ℝ] Line := reflection

private lemma det_reflection : A.det = -1 := by
  have h : A.toLinearMap = (-1 : ℝ) • (1 : Line →ₗ[ℝ] Line) := by
    ext x i
    simp [A, reflection]
  change LinearMap.det A.toLinearMap = -1
  rw [h, LinearMap.det_smul]
  simp [Line]

private lemma reflection_image : reflection '' K = K := by
  have h (x : Line) (hx : x ∈ K) : reflection x ∈ K := by
    change (∀ i, -1 ≤ -x i) ∧ (∀ i, -x i ≤ 1)
    exact ⟨fun i => by linarith [show x i ≤ 1 from hx.2 i],
      fun i => by linarith [show -1 ≤ x i from hx.1 i]⟩
  exact Subset.antisymm (image_subset_iff.mpr h) fun x hx => ⟨reflection x, h x hx, neg_neg x⟩

private lemma hfront : volume (frontier K) = 0 := (convex_Icc _ _).addHaar_frontier volume

private lemma image_ae :
    ∀ᵐ y ∂volume, ContinuousAt ((reflection '' K).indicator (fun _ => (3 : ℝ))) y := by
  rw [reflection_image]
  filter_upwards [compl_mem_ae_iff.mpr hfront] with y hy
  exact continuousOn_const.continuousAt_indicator hy

-- A reflection pulls a discontinuous zero extension back to a Riemann-integrable function.
example : BoxIntegral.Integrable B IntegrationParams.Riemann (K.indicator (fun _ => (3 : ℝ)))
    BoxAdditiveMap.volume := by
  exact (hasIntegral_riemann_pullback_of_regular B.isCompact_Icc hfront Subset.rfl
    (g := reflection) (A := fun _ => A) (fun x _ => A.hasFDerivAt.hasFDerivWithinAt)
    reflection.injective.injOn (fun _ _ => by rw [det_reflection]; norm_num) (f := fun _ => (3 : ℝ))
    ⟨3, fun _ _ => by norm_num⟩ image_ae).integrable

-- The signed determinant is negative; the positive volume factor belongs in the substitution.
example : HasIntegral B IntegrationParams.Riemann (K.indicator (fun _ => (3 : ℝ)))
    BoxAdditiveMap.volume (integral B IntegrationParams.Riemann
      ((reflection '' K).indicator (fun _ => (3 : ℝ))) BoxAdditiveMap.volume) := by
  have H := hasIntegral_riemann_substitution_of_regular B.isCompact_Icc hfront Subset.rfl
    (g := reflection) (A := fun _ => A) (fun x _ => A.hasFDerivAt.hasFDerivWithinAt)
    reflection.injective.injOn (fun _ _ => by rw [det_reflection]; norm_num) (J := B)
    (by rw [reflection_image])
    continuousOn_const (f := fun _ => (3 : ℝ)) ⟨3, fun _ _ => by norm_num⟩ image_ae
  simpa only [det_reflection, abs_neg, abs_one, one_mul] using H

-- The textbook version also covers an empty integration set, without a regularity witness there.
example : BoxIntegral.Integrable B IntegrationParams.Riemann
    ((∅ : Set Line).indicator (fun _ => (7 : ℝ))) BoxAdditiveMap.volume := by
  exact (riemann_substitution_of_contDiffOn (U := univ) (K := ∅) isOpen_univ (empty_subset _)
    isCompact_empty (by simp) (g := id) contDiffOn_id Function.injective_id.injOn (by simp)
    (I := B) (J := B) (empty_subset _) (by simp) (f := fun _ => (7 : ℝ))
    ⟨0, by simp⟩ (by simpa using (Eventually.of_forall fun y : Line =>
      (continuousAt_const : ContinuousAt (fun _ : Line => (0 : ℝ)) y)))).1

-- Use a discontinuous compactly supported target on a larger box and localize to its interior.
private def outerBox : Box (Fin 1) := ⟨fun _ => -2, fun _ => 2, fun _ => by norm_num⟩

example : let f := K.indicator (fun _ => (3 : ℝ))
    HasIntegral B IntegrationParams.Riemann
      ((Box.Ioo outerBox).indicator (fun x => |(fderiv ℝ reflection x).det| * f (reflection x)))
      BoxAdditiveMap.volume
      (integral outerBox IntegrationParams.Riemann f BoxAdditiveMap.volume) := by
  intro f
  have hK : K ⊆ Box.Ioo outerBox := fun x hx i _ =>
    ⟨by change -2 < x i; linarith [show -1 ≤ x i from hx.1 i],
     by change x i < 2; linarith [show x i ≤ 1 from hx.2 i]⟩
  have hs : tsupport f = K := by
    have he : Function.support f = K := by
      ext x; change K.indicator (fun _ => (3 : ℝ)) x ≠ 0 ↔ x ∈ K
      by_cases h : x ∈ K
      · rw [indicator_of_mem h]; exact iff_of_true (by norm_num) h
      · rw [indicator_of_notMem h]; exact iff_of_false (not_not_intro rfl) h
    change closure (Function.support f) = K; rw [he, B.isCompact_Icc.isClosed.closure_eq]
  have hc : ∀ᵐ y ∂volume, ContinuousAt f y := by simpa only [f, reflection_image] using image_ae
  have hb : ∃ C : ℝ, ∀ x ∈ Box.Icc outerBox, ‖f x‖ ≤ C := by
    refine ⟨3, fun x _ => ?_⟩; by_cases hx : x ∈ K <;> simp [f, hx]
  have hf := (AEContinuous.hasBoxIntegral volume hb hc IntegrationParams.Riemann).integrable
  refine hasIntegral_localized_compact_support B.isCompact_Icc
    (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)) hK reflection.injective.injOn
    A.contDiff.contDiffOn (fun x _ => ?_) (reflection_image.trans hs.symm) Subset.rfl
    (hs ▸ hK) hf
  rw [show fderiv ℝ (⇑reflection) x = A from A.hasFDerivAt.fderiv, det_reflection]; norm_num
