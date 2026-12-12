/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.InverseSingularValues
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NormNum.RealSqrt

open Matrix
open scoped Matrix

namespace MathlibExtTest.Analysis.Matrix.InverseSingularValues

-- A weighted permutation matrix with orthogonal columns of lengths 4, 4, 2. Its left and
-- right Gram matrices are different, and exact repeated values detect accidental deduplication.
private def A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 2; 0, 4, 0; 4, 0, 0]

private theorem forward_values (i : Fin 3) : A.toEuclideanLin.singularValues i = ![4,4,2] i := by
  let T := A.toEuclideanLin
  let G := T.adjoint ∘ₗ T
  have hG := T.isSymmetric_adjoint_comp_self
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : G.toMatrix b b = diagonal ![16,16,4] := by
    have hg : Aᴴ * A = diagonal ![16,16,4] := by
      ext j k; fin_cases j <;> fin_cases k <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [← hg]
    dsimp only [G, T]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change LinearMap.toMatrix b b (Matrix.toLin b b Aᴴ ∘ₗ Matrix.toLin b b A) = _
    rw [← Matrix.toLin_mul, LinearMap.toMatrix_toLin]
  have hroots := hG.sort_roots_charpoly_eq_eigenvalues hdim
  change (G.charpoly.roots.map RCLike.re).sort (· ≥ ·) = _ at hroots
  rw [← G.charpoly_toMatrix b, hmat, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])] at hroots
  have hl : List.ofFn (hG.eigenvalues hdim) = [16,16,4] := by
    rw [← hroots]
    have hs : ([16, 16, 4] : List ℝ).mergeSort (fun x y ↦ decide (y ≤ x)) = [16, 16, 4] :=
      List.mergeSort_of_pairwise (by norm_num)
    simpa [Fin.sum_univ_succ] using hs
  have hfun : hG.eigenvalues hdim = ![16, 16, 4] :=
    List.ofFn_inj.mp (by simpa [List.ofFn_succ] using hl)
  rw [T.singularValues_fin hdim, hfun]
  fin_cases i <;> norm_num

example (i : Fin 3) : A⁻¹.toEuclideanLin.singularValues i = ![1/2,1/4,1/4] i := by
  have hu : IsUnit A.det := by norm_num [A, Matrix.det_fin_three, isUnit_iff_ne_zero]
  rw [A.singularValues_inv_fin hu i]
  change (A.toEuclideanLin.singularValues (i.rev : ℕ))⁻¹ = _
  rw [forward_values i.rev]
  fin_cases i <;> norm_num [Fin.rev]

-- Reversal is trivial at dimension one; the theorem applies over the complex field as well.
example (M : Matrix (Fin 1) (Fin 1) ℂ) (h : IsUnit M.det) :
    M⁻¹.toEuclideanLin.singularValues 0 = (M.toEuclideanLin.singularValues 0)⁻¹ :=
  M.singularValues_inv_fin h 0

end MathlibExtTest.Analysis.Matrix.InverseSingularValues
