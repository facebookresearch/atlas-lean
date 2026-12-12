/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Modal.DegreeGuardedTransGrid

/-! Tests for the degree-guarded transitivity and grid clauses. -/

namespace CSLibExtTest.Logics.Modal.DegreeGuardedTransGrid

open MathlibExt.Logic.DegreeGuardedTransGridWanted

/-- The supplied pair consists of the transitivity clause and the grid clause. -/
example : degreeGuardedClauses.1 = (transClause, gridClause) := rfl

example : degreeGuardedClauses.{0, 0}.1.1 = transClause :=
  degreeGuardedClauses.{0, 0}.2.1

example : degreeGuardedClauses.{0, 0}.1.2 = gridClause :=
  degreeGuardedClauses.{0, 0}.2.2

/-- The degree guard with no witnesses is the conjunction of two empty conjunctions. -/
example (m : ℕ) (w : Fin m) (s : Fin 0 → Fin m) : degGe 0 w s = ⊤ ⊓ ⊤ := rfl

/-- Ramification is the degree guard with seven witnesses. -/
example {m : ℕ} (x : Fin m) (s : Fin 7 → Fin m) : ramifiedAt x s = degGe 7 x s := rfl

end CSLibExtTest.Logics.Modal.DegreeGuardedTransGrid
