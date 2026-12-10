/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.UnitaryEigenbasis

namespace MathlibExtTest.Analysis.InnerProductSpace.UnitaryEigenbasis

open Module

-- Multiplication by i is unitary, although its eigenvalue is not real.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    Complex.I • (1 : End ℂ E) ∈ unitary (End ℂ E) := by
  apply (End.mem_unitary_iff_exists_orthonormal_eigenbasis _).mpr
  exact ⟨stdOrthonormalBasis ℂ E, fun _ ↦ Complex.I, fun _ ↦ ⟨Complex.norm_I, rfl⟩⟩

-- The forward direction supplies a unit eigenvector and a unit-modulus eigenvalue.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] (T : End ℂ E) (hT : T ∈ unitary (End ℂ E)) :
    ∃ (x : E) (z : ℂ), ‖x‖ = 1 ∧ ‖z‖ = 1 ∧ T x = z • x := by
  obtain ⟨b, μ, h⟩ := (End.mem_unitary_iff_exists_orthonormal_eigenbasis T).mp hT
  let i : Fin (finrank ℂ E) := ⟨0, finrank_pos⟩
  exact ⟨b i, μ i, b.norm_eq_one i, h i⟩

end MathlibExtTest.Analysis.InnerProductSpace.UnitaryEigenbasis
