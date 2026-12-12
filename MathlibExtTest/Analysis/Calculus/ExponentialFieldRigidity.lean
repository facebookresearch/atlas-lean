/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.ExponentialFieldRigidity
import Mathlib.Analysis.InnerProductSpace.PiL2

open ExponentialFieldRigidity Real
open scoped ContDiff RealInnerProductSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Lebl II, Exercise 9.3.1: both coefficients of the differential in Euclidean coordinates.
example : ∃ F : Plane → ℝ, ContDiff ℝ ∞ F ∧ ∀ p v : Plane,
    fderiv ℝ F p v = p 0 * exp ((p 0)^2 + (p 1)^2) * v 0 +
      p 1 * exp ((p 0)^2 + (p 1)^2) * v 1 := by
  obtain ⟨hs, hd⟩ := radial_potential (E := Plane) 1
  refine ⟨_, hs, fun p v => ?_⟩
  rw [(hd p).fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [Fin.sum_univ_two]; ring

-- Projection onto the real axis is self-adjoint, yet its exponentially weighted field is not exact.
example : let A := Complex.ofRealCLM.comp Complex.reCLM
    ¬ ∃ F : ℂ → ℝ, ∀ z, HasFDerivAt F (exp (‖z‖ ^ 2) • innerSL ℝ (A z)) z := by
  intro A hF
  obtain ⟨a, ha⟩ := (exact_iff_scalar A).mp hF
  have h₁ := congrArg Complex.re (ha 1)
  have hI := congrArg Complex.im (ha Complex.I)
  simp [A, Complex.real_smul] at h₁ hI
  linarith

-- Every scalar multiple of the identity gives a field with a potential.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) :
    ∃ F : E → ℝ, ∀ x, HasFDerivAt F (exp (‖x‖ ^ 2) • innerSL ℝ (a • x)) x :=
  (exact_iff_scalar (a • ContinuousLinearMap.id ℝ E)).mpr ⟨a, fun _ => rfl⟩

-- The zero field still admits all constants and no nonconstant potentials.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → ℝ) :
    (∀ x, HasFDerivAt F (0 : E →L[ℝ] ℝ) x) ↔ ∃ b, ∀ x, F x = b := by
  constructor
  · intro hF
    exact ⟨F 0, fun x => is_const_of_fderiv_eq_zero (fun y => (hF y).differentiableAt)
      (fun y => (hF y).fderiv) x 0⟩
  · rintro ⟨b, hb⟩; rw [show F = fun _ => b from funext hb]; exact fun x => hasFDerivAt_const b x

-- Normalizing the value at zero fixes the additive constant for the identity field on the line.
example (F : ℝ → ℝ) (hF : ∀ x, HasFDerivAt F (exp (‖x‖ ^ 2) • innerSL ℝ x) x)
    (hz : F 0 = 0) (x : ℝ) : F x = (exp (x ^ 2) - 1) / 2 := by
  obtain ⟨a, b, ha, he⟩ := (potentials_iff (ContinuousLinearMap.id ℝ ℝ) F).mp hF
  have h₁ : a = 1 := by simpa [smul_eq_mul] using (ha 1).symm
  subst a
  have H := he 0
  rw [hz] at H; norm_num at H
  rw [he x, Real.norm_eq_abs, sq_abs]; linarith

-- A non-unit scalar and a nonzero additive constant give a potential via the reverse implication.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun y : E => -exp (‖y‖ ^ 2) + 7)
      (exp (‖x‖ ^ 2) • innerSL ℝ ((-2 : ℝ) • x)) x := by
  let A := (-2 : ℝ) • ContinuousLinearMap.id ℝ E
  apply (potentials_iff A _).mpr _ x
  refine ⟨-2, 7, fun _ => rfl, fun y => ?_⟩; ring
