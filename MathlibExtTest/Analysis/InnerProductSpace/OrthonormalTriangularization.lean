/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.OrthonormalTriangularization

open Module MathlibExt.Analysis.InnerProductSpace.OrthonormalTriangularization

-- Schur's theorem with the original binders, for a basis indexed by `Fin (finrank ℂ F)`.
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (T : F →ₗ[ℂ] F) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ F)) ℂ F,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular :=
  exists_orthonormalBasis_isUpperTriangular_of_complex (Fintype.card_fin _).symm T

-- Over `ℝ`: an orthonormal triangularizing basis forces the minimal polynomial to split into
-- monic linear factors.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (hb : (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular) :
    ∃ s : Multiset ℝ, minpoly ℝ T = (s.map fun a => Polynomial.X - Polynomial.C a).prod :=
  (exists_orthonormalBasis_isUpperTriangular_iff (Fintype.card_fin _).symm T).mp ⟨b, hb⟩

-- Over `ℝ`, the identity of `ℝ²` is triangularized by an orthonormal basis: its minimal
-- polynomial is `X - 1`.
example : ∃ b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
    (LinearMap.toMatrix b.toBasis b.toBasis
      (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))).IsUpperTriangular :=
  (exists_orthonormalBasis_isUpperTriangular_iff (by simp) _).mpr ⟨{1}, by simp [minpoly.one]⟩
