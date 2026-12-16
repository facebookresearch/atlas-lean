/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SpectralSteepestDescent
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd

/-!
# Tests for linear minimization and steepest descent under the spectral norm

Checks on concrete matrices: the compact singular value decomposition of `diag(3, 1)` has two
slots, its rank; the nuclear norm of the rectangular `2 × 3` matrix `!![2, 0, 0; 0, 3, 0]` is `5`;
for the rank-one matrix `E = diag(1, 0)`, both `-P(E) = -E` and `-1` minimize the pairing over
the unit spectral-norm ball, so the full-rank hypothesis of the uniqueness clause cannot be
dropped; and steepest descent for `diag(3, 1)` with sharpness `2` has the single step
`-2 • 1`.
-/

open Matrix MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
open scoped Matrix Matrix.Norms.L2Operator

namespace MathlibExtTest.LinearAlgebra.Matrix.SpectralSteepestDescent

/-- `diag(3, 1)` has rank `2`, so its compact singular value decomposition has two slots. -/
example : ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ),
    Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < s i) ∧
      (diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ) = U * diagonal s * Vᵀ := by
  obtain ⟨r, U, V, s, hr, hU, hV, hs, hG⟩ := exists_compact_svd (diagonal ![(3 : ℝ), 1])
  have h2 : r = 2 := by
    rw [← hr, rank_diagonal]
    simp [Fintype.card_subtype, Finset.filter_true_of_mem, Fin.forall_fin_two]
  subst h2
  exact ⟨U, V, s, hU, hV, hs, hG⟩

/-- The nuclear norm of the `2 × 3` matrix `!![2, 0, 0; 0, 3, 0]` is `2 + 3 = 5`, from the thin
factorization `1 * diagonal ![2, 3] * Vᵀ` with `V = !![1, 0; 0, 1; 0, 0]`. -/
example : nuclearNorm (!![2, 0, 0; 0, 3, 0] : Matrix (Fin 2) (Fin 3) ℝ) = 5 := by
  let V : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  have hA : (!![2, 0, 0; 0, 3, 0] : Matrix (Fin 2) (Fin 3) ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![2, 3] * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V]
  rw [hA, nuclearNorm_mul_diagonal_mul_transpose 1 V ![2, 3] (by simp) hV
    (fun i => by fin_cases i <;> norm_num)]
  norm_num [Fin.sum_univ_two]

/-- The rank-one matrix `diag(1, 0)`. -/
abbrev E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The canonical polar factor of the rank-one matrix `E = diag(1, 0)` is `E` itself. -/
theorem polarFactor_E : E.polarFactor = E := by
  let u : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let d : Fin 1 → ℝ := ![1]
  have hu : uᵀ * u = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [u, Matrix.mul_apply]
  have hE : E = u * diagonal d * uᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_diagonal, transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [u, d]
  nth_rw 1 [hE]
  rw [polarFactor_compact_svd u u d hu hu (fun i => by fin_cases i; norm_num [d])]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_one, transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [u]

/-- Below full rank the minimizer need not be unique: for `E = diag(1, 0)` and radius `1`, the
matrix `-1` lies in the unit spectral-norm ball, minimizes the pairing with `E` there, as
`-P(E) = -E` does, and differs from `-P(E)`. -/
example : ‖-(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 ∧
    (∀ T : Matrix (Fin 2) (Fin 2) ℝ, ‖T‖ ≤ 1 → (Eᵀ * -1).trace ≤ (Eᵀ * T).trace) ∧
    -(1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -(1 : ℝ) • E.polarFactor := by
  have h := spectral_ball_linear_minimization E 1 zero_le_one
  rw [polarFactor_E] at h ⊢
  have hval : (Eᵀ * -1).trace = (Eᵀ * (-(1 : ℝ) • E)).trace := by
    simp [E, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, fun T hT => hval ▸ h.2.1 T hT, fun he => ?_⟩
  · rw [norm_neg, ← diagonal_one, l2_opNorm_diagonal, pi_norm_const, norm_one]
  · have := congrFun (congrFun he 1) 1
    simp [E] at this

/-- Steepest descent for `G = diag(3, 1)` with sharpness `2`: here `‖G‖_* = 4`, and since `G` has
full rank the only step is `-(4 / 2) • 1 = -2 • 1`. -/
example (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hT : ∀ T' : Matrix (Fin 2) (Fin 2) ℝ,
      ((diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * T).trace + 2 / 2 * ‖T‖ ^ 2 ≤
        ((diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * T').trace + 2 / 2 * ‖T'‖ ^ 2) :
    T = -(2 : ℝ) • 1 := by
  have hσ : ∀ i, 0 ≤ (![3, 1] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have h := steepest_descent_spectral_norm (m := 2) (n := 2) 2 two_pos (diagonal ![3, 1])
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 1] (by simp) (by simp)
    hσ (by simp)
  have hN : nuclearNorm (diagonal ![(3 : ℝ), 1]) = 4 := by
    have := nuclearNorm_mul_diagonal_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(3 : ℝ), 1] (by simp) (by simp) hσ
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one] at this
    rw [this]
    norm_num [Fin.sum_univ_two]
  have hrank : (diagonal ![(3 : ℝ), 1]).rank = min 2 2 := by
    rw [rank_diagonal]
    simp [Fintype.card_subtype, Finset.filter_true_of_mem, Fin.forall_fin_two]
  rw [h.2.2 hrank T hT, hN]
  norm_num

end MathlibExtTest.LinearAlgebra.Matrix.SpectralSteepestDescent
