/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NormalOperatorSingularValues

namespace MathlibExtTest.Analysis.InnerProductSpace.NormalOperatorSingularValues

open Module LinearMap Matrix

private abbrev E := EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev M := toMatrixOrthonormal (EuclideanSpace.basisFun (Fin 3) ℂ)
private noncomputable abbrev D := Matrix.diagonal ![(0 : ℂ), Complex.I, -Complex.I]
private noncomputable abbrev T : End ℂ E := M.symm D

-- The distinct roots i and -i both contribute a 1; the kernel contributes a zero.
example : (Finset.univ : Finset (Fin (finrank ℂ E))).val.map
    (fun j : Fin (finrank ℂ E) ↦ T.singularValues j) = ([0, 1, 1] : List ℝ) := by
  have hd : M T = D := M.apply_symm_apply _
  have hn : IsStarNormal T := by
    constructor
    apply M.injective
    change M (star T * T) = M (T * star T)
    simp only [map_mul, map_star, hd, D, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [singularValues_eq_norm_roots_charpoly_of_isStarNormal _ hn,
    ← charpoly_toMatrix T (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis]
  change (M T).charpoly.roots.map _ = _
  rw [hd, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp [Fin.univ_val_map, List.ofFn_succ]

end MathlibExtTest.Analysis.InnerProductSpace.NormalOperatorSingularValues
