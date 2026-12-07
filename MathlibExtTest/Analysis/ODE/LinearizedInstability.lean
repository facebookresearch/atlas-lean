/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedInstability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for Lyapunov's indirect method, instability half.

The saddle `x' = x`, `y' = -y` (Jacobian `diag(1, -1)`, a real eigenvalue `1 > 0`) and the
unstable focus `x' = x - y`, `y' = x + y` (Jacobian with the non-real eigenvalues `1 ± i`) have an
unstable equilibrium at the origin: arbitrarily close to it, some solution segment ends at a fixed
positive distance from it. So does the origin for the nonlinear scalar field `x' = x - x³`, whose
Jacobian there is `1`. Every initial point of the saddle has a forward solution, so its origin is
not Lyapunov stable either. -/

@[expose] public section

open Matrix

namespace MathlibExtTest.Analysis.ODE.LinearizedInstability

open MathlibExt.Analysis.ODE.LinearizedInstability

-- A linear field `v ↦ A v` meets the smoothness and derivative hypotheses at the origin.
private theorem linear_hyps {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (fun v : ι → ℝ => A *ᵥ v) 0 = 0 ∧ ContDiff ℝ 1 (fun v : ι → ℝ => A *ᵥ v) ∧
      HasFDerivAt (fun v : ι → ℝ => A *ᵥ v)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) 0 := by
  have hlin : (fun v : ι → ℝ => A *ᵥ v) = ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' A)) := by
    funext v
    simp [Matrix.toLin'_apply]
  refine ⟨mulVec_zero A, ?_, ?_⟩
  · rw [hlin]
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' A)).contDiff
  · rw [hlin]
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' A)).hasFDerivAt

-- The Jacobian `diag(1, -1)` of the saddle.
private noncomputable def saddle : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]

-- Its eigenvalue `1` has positive real part.
private theorem one_mem_spectrum_saddle : (1 : ℂ) ∈ spectrum ℂ (saddle.map (algebraMap ℝ ℂ)) := by
  rw [saddle, diagonal_map (map_zero _), spectrum_diagonal]
  exact ⟨0, by simp⟩

-- So the origin is an unstable equilibrium of the saddle.
example : ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 2 → ℝ, ‖x₀ - 0‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (saddle *ᵥ x t) t) ∧
      ε ≤ ‖x T - 0‖ := by
  obtain ⟨h0, hC, hD⟩ := linear_hyps saddle
  exact exists_unstable_of_hasFDerivAt h0 hC hD ⟨1, one_mem_spectrum_saddle, by norm_num⟩

-- The Jacobian of the unstable focus `x' = x - y`, `y' = x + y`.
private def focus : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

-- Its eigenvalue `1 + i` is not real and has positive real part.
private theorem one_add_I_mem_spectrum_focus :
    1 + Complex.I ∈ spectrum ℂ (focus.map (algebraMap ℝ ℂ)) := by
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (1 + Complex.I) -
      focus.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [det_fin_two, Algebra.algebraMap_eq_smul_one]
    simp [focus]
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, hdet]
  exact not_isUnit_zero

-- So the origin is an unstable equilibrium of the focus.
example : ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 2 → ℝ, ‖x₀ - 0‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (focus *ᵥ x t) t) ∧
      ε ≤ ‖x T - 0‖ := by
  obtain ⟨h0, hC, hD⟩ := linear_hyps focus
  exact exists_unstable_of_hasFDerivAt h0 hC hD
    ⟨1 + Complex.I, one_add_I_mem_spectrum_focus, by norm_num⟩

-- The nonlinear scalar field `x' = x - x³`, on `ℝ^(Fin 1)`.
private noncomputable def cubic : (Fin 1 → ℝ) → Fin 1 → ℝ := fun v _ => v 0 - v 0 ^ 3

private theorem cubic_contDiff : ContDiff ℝ 1 cubic := by
  unfold cubic
  fun_prop

-- Its Jacobian at the origin is the `1 × 1` matrix `1`.
private theorem cubic_hasFDerivAt :
    HasFDerivAt cubic (LinearMap.toContinuousLinearMap (Matrix.toLin' !![(1 : ℝ)])) 0 := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  have h0 : HasFDerivAt (fun v : Fin 1 → ℝ => v 0) (ContinuousLinearMap.proj 0)
      (0 : Fin 1 → ℝ) :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 1 => ℝ) 0 0
  have h := h0.sub (h0.pow 3)
  have hfun : (fun v => cubic v 0) = (fun v : Fin 1 → ℝ => v 0) - fun v => v 0 ^ 3 := by
    funext v
    simp [cubic]
  simp only [Fin.zero_eta, Fin.isValue]
  rw [hfun]
  convert h using 1
  ext v
  simp [Matrix.toLin'_apply, Matrix.vecHead]

private theorem one_mem_spectrum_one :
    (1 : ℂ) ∈ spectrum ℂ ((!![(1 : ℝ)]).map (algebraMap ℝ ℂ)) := by
  have h1 : (!![(1 : ℝ)]).map (algebraMap ℝ ℂ) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [h1, spectrum.one_eq]
  rfl

-- So the origin is an unstable equilibrium of `x' = x - x³`.
example : ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 1 → ℝ, ‖x₀ - 0‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
    ∃ x : ℝ → Fin 1 → ℝ, x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (cubic (x t)) t) ∧
      ε ≤ ‖x T - 0‖ :=
  exists_unstable_of_hasFDerivAt (by funext i; simp [cubic]) cubic_contDiff cubic_hasFDerivAt
    ⟨1, one_mem_spectrum_one, by norm_num⟩

-- Every initial point `(a, b)` has the forward solution `t ↦ (e^t a, e^{-t} b)` of the saddle, so
-- its origin is not Lyapunov stable.
example : ¬ MathlibExt.Analysis.ODE.IsLyapunovStable (fun v : Fin 2 → ℝ => saddle *ᵥ v) 0 := by
  obtain ⟨h0, hC, hD⟩ := linear_hyps saddle
  refine not_isLyapunovStable_of_hasFDerivAt h0 hC hD ⟨1, one_mem_spectrum_saddle, by norm_num⟩
    (Filter.Eventually.of_forall fun y =>
      ⟨fun t => ![Real.exp t * y 0, Real.exp (-t) * y 1], ?_, fun t _ => ?_⟩)
  · ext i
    fin_cases i <;> simp
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [saddle, mulVec, dotProduct, Fin.sum_univ_two, diagonal] using
        (Real.hasDerivAt_exp t).mul_const (y 0)
    · simpa [saddle, mulVec, dotProduct, Fin.sum_univ_two, diagonal] using
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const (y 1)

end MathlibExtTest.Analysis.ODE.LinearizedInstability
