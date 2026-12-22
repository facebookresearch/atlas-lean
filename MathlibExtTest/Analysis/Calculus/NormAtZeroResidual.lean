/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.NormAtZeroResidual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Pow

open Filter Set NormAtZeroResidual
open scoped Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §8.3, Exercise 8.3.2, p. 43, https://www.jirka.org/ra/.
-- The displayed square root is the genuine Euclidean norm, not the product sup norm.
example : ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) =>
    Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) 0 := by
  have eqn (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp_rw [← eqn]; exact not_differentiableAt_norm_zero _

-- A nonlinear example with a zero derivative does not develop a cusp after taking its norm.
example : HasFDerivAt (fun x : ℝ => ‖x ^ 2‖) (0 : ℝ →L[ℝ] ℝ) 0 := by
  have hf : HasFDerivAt (fun x : ℝ => x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
  exact (hasFDerivAt_iff hf (by norm_num) 0).mpr ⟨rfl, rfl⟩

-- Conversely any derivative of the scalar norm at a zero would force the original derivative
-- to vanish, including when the original map is not linear.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {x : E} {A : E →L[ℝ] F} (hf : HasFDerivAt f A x)
    (hz : f x = 0) (hne : A ≠ 0) : ¬ DifferentiableAt ℝ (fun y => ‖f y‖) x :=
  fun hd => hne ((hasFDerivAt_iff hf hz _).mp hd.hasFDerivAt).1

private abbrev X := PiLp 1 (fun _ : Fin 2 => ℝ)
private noncomputable abbrev pr (i : Fin 2) : X →L[ℝ] ℝ := PiLp.proj 1 _ i

-- With ℓ¹ on the plane, |x₁| has optimal first-order error one. A different linear functional
-- s·x₂ ties zero for exactly −1≤s≤1. In particular a nonzero approximant can be optimal.
private theorem norm_proj : ‖pr 0‖ = 1 := by
  apply le_antisymm
  · exact (pr 0).opNorm_le_bound zero_le_one (fun x => by simpa using PiLp.norm_apply_le x 0)
  · have H := (pr 0).le_opNorm (PiLp.single 1 0 1)
    simpa [pr, PiLp.single_apply, PiLp.norm_single] using H

example : IsLeast {c : ℝ | 0 ≤ c ∧ ∃ L : X →L[ℝ] ℝ, ∀ ε > 0,
    ∀ᶠ y in 𝓝 (0 : X), |‖pr 0 y‖ - L y| ≤ (c + ε) * ‖y‖} 1 := by
  simpa only [sub_zero, norm_proj] using least_error ((pr 0).hasFDerivAt (x := 0)) (map_zero _)

example (s : ℝ) : (∀ ε > 0, ∀ᶠ x in 𝓝 (0 : X), abs (|x 0| - s * x 1) ≤ (1 + ε) * ‖x‖) ↔
    |s| ≤ 1 := by
  have H := residual_bound_iff ((pr 0).hasFDerivAt (x := 0)) (map_zero _) (s • pr 1) 1
  simp only [sub_zero, smul_apply, smul_eq_mul, PiLp.proj_apply, pr, Real.norm_eq_abs] at H
  rw [H]; constructor
  · intro h; have h1 := h (PiLp.single 1 1 1) (by simp [PiLp.norm_single])
    simpa [PiLp.single_apply] using h1
  · intro hs x hx
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at hx
    rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (x 1))]
