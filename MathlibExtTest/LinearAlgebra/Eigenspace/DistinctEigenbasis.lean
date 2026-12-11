/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.LinearAlgebra.Eigenspace.DistinctEigenbasis

namespace MathlibExtTest.LinearAlgebra.Eigenspace.DistinctEigenbasis

open Module

-- Each diagonal entry in the supplied basis is the eigenvalue indexing that entry.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : End K V) [DecidableEq T.Eigenvalues] (h : Fintype.card T.Eigenvalues = finrank K V) :
    ∃ b : Basis T.Eigenvalues K V,
      LinearMap.toMatrix b b T = Matrix.diagonal (fun a : T.Eigenvalues ↦ (a : K)) := by
  obtain ⟨b, hb⟩ := T.exists_eigenbasis_of_card_eigenvalues_eq_finrank h
  refine ⟨b, Matrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst j
    simp [LinearMap.toMatrix_apply, (hb i).apply_eq_smul]
  · simp [LinearMap.toMatrix_apply, (hb j).apply_eq_smul, hij]

end MathlibExtTest.LinearAlgebra.Eigenspace.DistinctEigenbasis
