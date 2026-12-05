/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Block diagonal and reindexing of unitary matrices

Let R be a commutative star ring and n,m finite index types. If U∈U(n,R), V∈U(m,R), then
diag(U,V) is unitary on n⊕m. Reindexing a unitary along n≃m also preserves unitarity.
-/

@[expose] public section

namespace Matrix

universe u v w

variable {n : Type u} {m : Type v} {R : Type w}
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable [CommRing R] [StarRing R]

/-- **Block diagonal of two unitaries.**

Let R be a commutative star ring, n,m finite index types and U,V unitary matrices over R of
those sizes. Then [[U,0],[0,V]] belongs to U(n⊕m,R).
-/
theorem fromBlocks_diagonal_mem_unitaryGroup
    {U : Matrix n n R} {V : Matrix m m R}
    (hU : U ∈ Matrix.unitaryGroup n R)
    (hV : V ∈ Matrix.unitaryGroup m R) :
    Matrix.fromBlocks U 0 0 V ∈ Matrix.unitaryGroup (n ⊕ m) R := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  have hConj : (Matrix.fromBlocks U 0 0 V)ᴴ =
      Matrix.fromBlocks Uᴴ 0 0 Vᴴ := by
    rw [Matrix.fromBlocks_conjTranspose]
    simp
  have hStar : star (Matrix.fromBlocks U 0 0 V) =
      Matrix.fromBlocks (star U) 0 0 (star V) := by
    calc star (Matrix.fromBlocks U 0 0 V)
        = (Matrix.fromBlocks U 0 0 V)ᴴ := rfl
      _ = Matrix.fromBlocks Uᴴ 0 0 Vᴴ := hConj
      _ = Matrix.fromBlocks (star U) 0 0 (star V) := rfl
  rw [hStar, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  rw [hU, hV, Matrix.fromBlocks_one]


end Matrix
