/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.SemisimpleLineRepresentation

/-- A Lie algebra with non-degenerate Killing form in characteristic zero acts trivially on any
line. -/
example (K L V : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (hV : Module.finrank K V = 1) (x : L) (v : V) :
    ⁅x, v⁆ = 0 :=
  LieAlgebra.lie_eq_zero_of_finrank_eq_one_of_hasTrivialRadical K L V hV x v

/-- Equivalently, the representation map is zero. -/
example (K L V : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (hV : Module.finrank K V = 1) (x : L) :
    LieModule.toEnd K L V x = 0 := by
  ext v
  simpa using LieAlgebra.lie_eq_zero_of_finrank_eq_one_of_hasTrivialRadical K L V hV x v
