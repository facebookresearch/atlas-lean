/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.EigenbasisDimension

namespace MathlibExtTest.LinearAlgebra.Eigenspace.EigenbasisDimension

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : End K V)

-- A strict dimension deficit precludes an eigenbasis.
example (h : (∑ μ : T.Eigenvalues, finrank K (T.eigenspace μ)) < finrank K V) :
    ¬ ∃ (b : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K),
      ∀ i, T.HasEigenvector (μ i) (b i) := fun he ↦
  h.ne' (T.exists_eigenbasis_iff_finrank_eq_sum_finrank_eigenspace.mp he)

-- On the zero space, the empty sum gives the empty eigenbasis.
example [Subsingleton V] : ∃ (b : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K),
    ∀ i, T.HasEigenvector (μ i) (b i) := by
  apply T.exists_eigenbasis_iff_finrank_eq_sum_finrank_eigenspace.mpr
  simp [finrank_eq_zero_of_subsingleton]

end MathlibExtTest.LinearAlgebra.Eigenspace.EigenbasisDimension
