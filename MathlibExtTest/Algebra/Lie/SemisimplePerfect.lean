/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.SemisimplePerfect

/-- A Lie algebra with non-degenerate Killing form over a field of characteristic zero equals its
derived algebra. -/
example (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] :
    ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ :=
  LieAlgebra.lie_top_top_eq_top_of_hasTrivialRadical K L

/-- Every element is a sum of brackets: the first term of the derived series is everything. -/
example (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.HasTrivialRadical K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieAlgebra.lie_top_top_eq_top_of_hasTrivialRadical K L
