/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.InfinitesimalHomeostasis
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases

/-!
# A stable equilibrium with exceptional input sensitivity

For `x' = t² − x`, `y' = x − y`, the equilibrium output is `t²`. Its derivative vanishes
at zero although the homeostasis minor is one. At every other parameter the input
sensitivity is nonzero. The same field checks the signed formula away from zero.
-/

open InputOutputNetwork Matrix Filter Topology

private abbrev V := Fin 2 → ℝ

/-- The state Jacobian of the two-coordinate tracking system.

Sources: original example for Wang, Huang, Antoneli and Golubitsky, §1.2, equation (1.3). -/
private def J : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 1, -1]

/-- The input-only quadratic forcing is added to the linear state dynamics.

Sources: original example testing equation (1.3) of Wang, Huang, Antoneli and Golubitsky. -/
private noncomputable def field (p : ℝ × V) : V := J *ᵥ p.2 + p.1 ^ 2 • Pi.single 0 1

/-- Both equilibrium coordinates equal the square of the input.

Sources: obtained by solving the two linear state equations of the example above. -/
private def branch (t : ℝ) : V := fun _ ↦ t ^ 2

private theorem equilibrium (t : ℝ) : field (t, branch t) = 0 := by
  ext i
  fin_cases i <;> simp [field, branch, J, dotProduct, Fin.sum_univ_two]

/-- The differential has state part `J` and direct input column `(2t, 0)`.

Sources: obtained by differentiating the explicit polynomial field above. -/
private noncomputable def differential (t : ℝ) : ℝ × V →L[ℝ] V :=
  (J.mulVecLin.toContinuousLinearMap.comp (.snd ℝ ℝ V)) +
    ((2 * t) • ContinuousLinearMap.fst ℝ ℝ V).smulRight (Pi.single 0 1)

private theorem field_derivative (t : ℝ) : HasFDerivAt field (differential t) (t, branch t) := by
  have h₁ := (J.mulVecLin.toContinuousLinearMap.comp (.snd ℝ ℝ V)).hasFDerivAt
    (x := (t, branch t))
  have h₂ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, branch t))).pow 2).smul_const
    (Pi.single 0 (1 : ℝ) : V)
  simpa [field, differential, two_nsmul, two_mul] using h₁.add h₂

private theorem jacobian (t : ℝ) : stateJacobian (differential t) = J := by
  ext i j
  simp [stateJacobian, LinearMap.toMatrix'_apply, differential]

private theorem forcing (t : ℝ) : differential t (1, 0) = Pi.single 0 (2 * t) := by
  ext i
  by_cases hi : i = 0 <;> simp [differential, hi]

private theorem stable : J.IsHurwitz := by
  intro z hz
  contrapose! hz
  rw [spectrum.mem_iff, not_not, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hn : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  simpa [J, Matrix.det_fin_two, Matrix.algebraMap_matrix_apply, sub_neg_eq_add]
    using mul_ne_zero hn hn

private theorem minor : (homeostasisMatrix (n := 0) J).det = 1 := by
  rw [det_fin_one]
  rfl

example : J.IsHurwitz ∧ (∀ t, field (t, branch t) = 0) ∧
    (∀ t : ℝ, t ≠ 0 → differential t (1, 0) 0 ≠ 0) ∧
    deriv (fun s ↦ branch s 1) 0 = 0 ∧
    (homeostasisMatrix (stateJacobian (differential 0))).det ≠ 0 := by
  refine ⟨stable, equilibrium, ?_, ?_, ?_⟩
  · intro t ht
    simp [forcing, ht]
  · have h := infinitesimalHomeostasis_iff (n := 0) (field_derivative 0)
      (show DifferentiableAt ℝ branch 0 by unfold branch; fun_prop)
      (.of_forall equilibrium) (forcing 0)
      (by rw [jacobian]; exact det_ne_zero_of_linearStability stable)
    exact h.mpr (Or.inl (by norm_num))
  · rw [jacobian, minor]
    exact one_ne_zero

example : HasDerivAt (fun s ↦ branch s 1) 2 1 := by
  have h := output_hasDerivAt (n := 0) (field_derivative 1)
    (show DifferentiableAt ℝ branch 1 by unfold branch; fun_prop)
    (.of_forall equilibrium) (forcing 1)
    (by rw [jacobian]; exact det_ne_zero_of_linearStability stable)
  rw [jacobian, minor] at h
  simpa [J, Matrix.det_fin_two] using h
