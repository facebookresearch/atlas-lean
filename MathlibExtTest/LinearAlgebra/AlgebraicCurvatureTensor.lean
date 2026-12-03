/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.AlgebraicCurvatureTensor

/-!
# Tests for algebraic curvature tensors and sectional curvature
-/

@[expose] public section

open AlgebraicCurvatureTensor
open scoped RealInnerProductSpace

namespace MathlibExtTest.LinearAlgebra.AlgebraicCurvatureTensor

-- The constant-curvature tensor with `c = 1` on `ℝ³` (the curvature tensor of the unit sphere at
-- a point) is an algebraic curvature tensor with scalar contraction `3 · 2 · 1 = 6`.
example : IsAlgebraicCurvatureTensor (constantCurvature (V := EuclideanSpace ℝ (Fin 3)) 1) :=
  isAlgebraicCurvatureTensor_constantCurvature 1

example : scalarContraction (constantCurvature 1) (EuclideanSpace.basisFun (Fin 3) ℝ) = 6 := by
  rw [scalarContraction_constantCurvature, finrank_euclideanSpace_fin]
  norm_num

-- Two standard basis vectors of `ℝ²` are independent, so their squared area is positive.
example : 0 < wedgeNormSq (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (EuclideanSpace.single 1 1) := by
  rw [wedgeNormSq_pos_iff]
  convert (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent using 1
  ext i : 1
  fin_cases i <;> simp

-- Edge case: a vector and itself span no plane.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V) :
    wedgeNormSq v v = 0 := by
  rw [wedgeNormSq, real_inner_self_eq_norm_sq]
  ring

-- An algebraic curvature tensor all of whose sectional curvatures vanish is zero.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hR : IsAlgebraicCurvatureTensor R)
    (h : ∀ v w, LinearIndependent ℝ ![v, w] → sectionalCurvature R v w = 0) : R = 0 := by
  rw [(hR.sectionalCurvature_eq_const_iff 0).mp h]
  ext
  simp

-- In dimension two, the Ricci contraction on a basis vector is the sectional curvature of the
-- plane, and the Ricci contraction does not depend on the orthonormal basis.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hR : IsAlgebraicCurvatureTensor R)
    (b : OrthonormalBasis (Fin 2) ℝ V) :
    ricciContraction R b (b 0) (b 0) = sectionalCurvature R (b 0) (b 1) := by
  rw [hR.ricciContraction_self_eq_sum_sectionalCurvature,
    show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]

example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b b' : OrthonormalBasis (Fin 2) ℝ V) (v w : V) :
    ricciContraction R b v w = ricciContraction R b' v w :=
  ricciContraction_eq_ricciContraction R b b' v w

-- Algebraic curvature tensors are closed under linear combinations: `2 R₁ + 3 R₂` is one.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R₁ R₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (h₁ : IsAlgebraicCurvatureTensor R₁)
    (h₂ : IsAlgebraicCurvatureTensor R₂) :
    IsAlgebraicCurvatureTensor ((2 : ℝ) • R₁ + (3 : ℝ) • R₂) :=
  (h₁.smul 2).add (h₂.smul 3)

end MathlibExtTest.LinearAlgebra.AlgebraicCurvatureTensor
