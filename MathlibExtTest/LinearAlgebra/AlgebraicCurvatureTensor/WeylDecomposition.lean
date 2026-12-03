/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.AlgebraicCurvatureTensor.WeylDecomposition

/-!
# Tests for the Kulkarni–Nomizu product and the Weyl–Schouten decomposition
-/

@[expose] public section

open AlgebraicCurvatureTensor
open scoped RealInnerProductSpace

namespace MathlibExtTest.LinearAlgebra.AlgebraicCurvatureTensor.WeylDecomposition

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- `g ⊙ g` is an algebraic curvature tensor, and `constantCurvature 2 = g ⊙ g`.
example : IsAlgebraicCurvatureTensor (kulkarniNomizu (innerₗ V) (innerₗ V)) :=
  isAlgebraicCurvatureTensor_kulkarniNomizu isSymm_inner isSymm_inner

example : constantCurvature (V := V) 2 = kulkarniNomizu (innerₗ V) (innerₗ V) := by
  rw [constantCurvature_eq_smul_kulkarniNomizu]
  norm_num

-- On `ℝ³` with its standard basis, the Ricci contraction of `g ⊙ g` is `2 (3 - 1) g = 4 g`.
example (v w : EuclideanSpace ℝ (Fin 3)) :
    ricciContraction (kulkarniNomizu (innerₗ _) (innerₗ _)) (EuclideanSpace.basisFun (Fin 3) ℝ)
      v w = 4 * ⟪v, w⟫ := by
  rw [ricciContraction_kulkarniNomizu_innerₗ, finrank_euclideanSpace_fin]
  have h : ∑ i, innerₗ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) = 3 := by
    simp
  rw [h]
  simp only [innerₗ_apply_apply]
  ring

-- The Weyl–Schouten decomposition and trace-freeness of the Weyl tensor in dimension `4`.
example (R : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin 4)) :
    ricciContraction (weyl R (EuclideanSpace.basisFun (Fin 4) ℝ))
      (EuclideanSpace.basisFun (Fin 4) ℝ) v w = 0 :=
  ricciContraction_weyl (by simp) R _ _ v w

-- The constant-curvature tensor on `ℝ⁴` has vanishing Weyl tensor.
example : weyl (constantCurvature 1) (EuclideanSpace.basisFun (Fin 4) ℝ) = 0 := by
  have h : constantCurvature (V := EuclideanSpace ℝ (Fin 4)) 1 =
      0 + kulkarniNomizu ((1 / 2 : ℝ) • innerₗ _) (innerₗ _) := by
    rw [zero_add, kulkarniNomizu_smul_left, constantCurvature_eq_smul_kulkarniNomizu]
  exact weyl_eq_of_eq_add_kulkarniNomizu (by simp) _ (fun v w ↦ by simp [ricciContraction]) h

-- Basis independence of the Schouten form and the Weyl tensor.
example (R : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) :
    weyl R b = weyl R (EuclideanSpace.basisFun (Fin 4) ℝ) ∧
      schouten R b = schouten R (EuclideanSpace.basisFun (Fin 4) ℝ) :=
  ⟨_root_.AlgebraicCurvatureTensor.weyl_eq_weyl R b _,
    _root_.AlgebraicCurvatureTensor.schouten_eq_schouten R b _⟩

-- In dimension two the Schouten form is the junk value `0`, so the Weyl tensor is `R` itself.
example (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :
    schouten R (EuclideanSpace.basisFun (Fin 2) ℝ) = 0 ∧
      weyl R (EuclideanSpace.basisFun (Fin 2) ℝ) = R := by
  have h2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  have hs : schouten R (EuclideanSpace.basisFun (Fin 2) ℝ) = 0 := by
    ext v w
    rw [schouten_apply, h2]
    norm_num
  refine ⟨hs, ?_⟩
  rw [weyl, hs]
  ext v w x y
  simp [kulkarniNomizu_apply]

-- In dimension three, every algebraic curvature tensor is `P ⊙ g`, and its Weyl tensor vanishes.
example {R : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    (hR : IsAlgebraicCurvatureTensor R) :
    R = kulkarniNomizu (schouten R (EuclideanSpace.basisFun (Fin 3) ℝ)) (innerₗ _) :=
  hR.eq_kulkarniNomizu_schouten_of_finrank_eq_three (by simp) _

-- In dimension two, every algebraic curvature tensor has constant sectional curvature.
example {R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (hR : IsAlgebraicCurvatureTensor R) :
    R = constantCurvature (R (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)) := by
  simpa using hR.eq_constantCurvature_of_orthonormalBasis_fin_two (EuclideanSpace.basisFun _ ℝ)

end MathlibExtTest.LinearAlgebra.AlgebraicCurvatureTensor.WeylDecomposition
