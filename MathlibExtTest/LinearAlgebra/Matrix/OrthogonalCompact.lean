/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.OrthogonalCompact

@[expose] public section

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.OrthogonalCompact

-- The compactness instances synthesise for the orthogonal, special orthogonal, unitary and
-- special unitary groups.
example : CompactSpace (orthogonalGroup (Fin 3) ℝ) := inferInstance
example : CompactSpace (specialOrthogonalGroup (Fin 3) ℝ) := inferInstance
example : CompactSpace (unitaryGroup (Fin 2) ℂ) := inferInstance
example : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) := inferInstance

-- The compactness statements as subsets of the matrix space.
example (n : ℕ) : IsCompact (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  isCompact_orthogonalGroup (Fin n)

example (n : ℕ) :
    IsCompact (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  isCompact_specialOrthogonalGroup (Fin n)

-- Edge case: the empty index type.
example : IsCompact (orthogonalGroup (Fin 0) ℝ : Set (Matrix (Fin 0) (Fin 0) ℝ)) :=
  isCompact_orthogonalGroup (Fin 0)

-- A consequence: the trace attains a maximum on `O(n)`.
example (n : ℕ) : ∃ A ∈ (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)),
    ∀ B ∈ (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)), B.trace ≤ A.trace :=
  (isCompact_orthogonalGroup (Fin n)).exists_isMaxOn ⟨1, (orthogonalGroup (Fin n) ℝ).one_mem⟩
    (Continuous.matrix_trace continuous_id).continuousOn

-- The unitary operators of a finite-dimensional inner product space are compact.
example : IsCompact (unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  ContinuousLinearMap.isCompact_unitary

-- The unitary elements of a finite-dimensional C⋆-algebra such as `ℂ` form a compact space.
example : CompactSpace (unitary ℂ) := inferInstance

end MathlibExtTest.LinearAlgebra.Matrix.OrthogonalCompact
