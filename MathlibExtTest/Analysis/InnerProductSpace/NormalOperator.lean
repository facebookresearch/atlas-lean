/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.NormalOperator

open LinearMap Module Module.End

-- Consumer of the complex spectral theorem with the original binders: normal gives an
-- orthonormal eigenbasis, and an orthonormal eigenbasis gives normality.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) :
    IsStarNormal T ↔
      ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E, ∀ i, ∃ μ : ℂ, HasEigenvector T μ (b i) :=
  (isStarNormal_tfae_complex T).out 1 3

-- Over `ℝ`: the identity is normal, so its kernel and range are complementary.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsCompl (1 : E →ₗ[ℝ] E).ker (1 : E →ₗ[ℝ] E).range :=
  IsStarNormal.isCompl_ker_range inferInstance

-- Orthogonality of eigenvectors for distinct eigenvalues, with the original binders.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {T : E →ₗ[ℂ] E} (hT : IsStarNormal T) {u v : E} (hu : HasEigenvector T 1 u)
    (hv : HasEigenvector T 2 v) : inner ℂ u v = 0 :=
  hT.inner_eq_zero_of_hasEigenvector hu hv (by norm_num)
