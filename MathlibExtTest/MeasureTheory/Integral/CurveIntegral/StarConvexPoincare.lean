/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Convex
public import MathlibExt.MeasureTheory.Integral.CurveIntegral.StarConvexPoincare

@[expose] public section

open Set Complex

namespace MathlibExtTest.MeasureTheory.Integral.CurveIntegral.StarConvexPoincare

-- A closed complex `1`-form on the slit plane, which is star-convex about `1` but not convex,
-- has a potential.
example {ω : ℂ → ℂ →L[ℂ] ℂ} (hω : DifferentiableOn ℝ ω slitPlane)
    (hdω : ∀ a ∈ slitPlane, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ f : ℂ → ℂ, ∀ a ∈ slitPlane, HasFDerivAt f (ω a) a :=
  starConvex_one_slitPlane.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_slitPlane hω hdω

-- In particular a constant form has a potential.
example (L : ℂ →L[ℂ] ℂ) : ∃ f : ℂ → ℂ, ∀ a ∈ slitPlane, HasFDerivAt f L a :=
  starConvex_one_slitPlane.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_slitPlane
    (ω := fun _ ↦ L) (differentiableOn_const L) (by simp)

-- Two potentials on the slit plane differ by a constant.
example (L : ℂ →L[ℂ] ℂ) {f g : ℂ → ℂ} (hf : ∀ a ∈ slitPlane, HasFDerivAt f L a)
    (hg : ∀ a ∈ slitPlane, HasFDerivAt g L a) : ∃ C, slitPlane.EqOn f (g · + C) :=
  starConvex_one_slitPlane.exists_eqOn_add_of_hasFDerivAt (ω := fun _ ↦ L) isOpen_slitPlane hf hg

-- The radial potential of a constant real `1`-form on `ℝ`.
example (L : ℝ →L[ℝ] ℝ) (b : ℝ) :
    HasFDerivAt (fun b ↦ ∫ _ in (0 : ℝ)..1, L (b - 0)) L b := by
  have h := (starConvex_univ (0 : ℝ)).hasFDerivAt_integral_lineMap_of_fderiv_symmetric
    (ω := fun _ ↦ L) isOpen_univ (differentiableOn_const L) (by simp) (mem_univ b)
  simpa using h

-- Two potentials on a preconnected open set differ by a constant.
example {ω : ℂ → ℂ →L[ℂ] ℂ} {f g : ℂ → ℂ} (hf : ∀ a ∈ Metric.ball (0 : ℂ) 1, HasFDerivAt f (ω a) a)
    (hg : ∀ a ∈ Metric.ball (0 : ℂ) 1, HasFDerivAt g (ω a) a) :
    ∃ C, (Metric.ball (0 : ℂ) 1).EqOn f (g · + C) :=
  Metric.isOpen_ball.exists_eqOn_add_of_hasFDerivAt (convex_ball _ _).isPreconnected hf hg

-- A closed `1`-form on the punctured plane, which is not star-convex, is exact near each point.
example {ω : ℂ → ℂ →L[ℝ] ℂ} (hω : DifferentiableOn ℝ ω {0}ᶜ)
    (hdω : ∀ a ∈ ({0}ᶜ : Set ℂ), ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) (z : ℂ)
    (hz : z ≠ 0) :
    ∃ t ∈ nhds z, t ⊆ {0}ᶜ ∧ ∃ f : ℂ → ℂ, ∀ a ∈ t, HasFDerivAt f (ω a) a :=
  isOpen_compl_singleton.exists_mem_nhds_forall_hasFDerivAt_of_fderiv_symmetric hω hdω hz

-- A smooth closed real `1`-form on a star-convex open set has a smooth potential, and for `C¹`
-- forms exactness and closedness are equivalent.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {s : Set E} {c : E} (hs : StarConvex ℝ c s)
    (hso : IsOpen s) {ω : E → E →L[ℝ] F} (hω : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω s)
    (hdω : ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ f : E → F, ContDiffOn ℝ ((⊤ : ℕ∞) + 1) f s ∧ ∀ a ∈ s, HasFDerivAt f (ω a) a :=
  hs.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric hso le_top hω hdω

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {s : Set E} {c : E} (hs : StarConvex ℝ c s)
    (hso : IsOpen s) {ω : E → E →L[ℝ] F} (hω : ContDiffOn ℝ 1 ω s)
    (hexact : ∃ f : E → F, ∀ a ∈ s, HasFDerivAt f (ω a) a) :
    ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x :=
  (hs.exists_forall_hasFDerivAt_iff_fderiv_symmetric hso hω).mp hexact

-- Edge case: on the empty set every form is exact.
example {ω : ℝ → ℝ →L[ℝ] ℝ} : ∃ f : ℝ → ℝ, ∀ a ∈ (∅ : Set ℝ), HasFDerivAt f (ω a) a :=
  (starConvex_empty (0 : ℝ)).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_empty
    differentiableOn_empty fun _ h ↦ h.elim

end MathlibExtTest.MeasureTheory.Integral.CurveIntegral.StarConvexPoincare
