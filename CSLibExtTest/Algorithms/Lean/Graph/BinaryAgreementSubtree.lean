/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree
meta import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree

/-! Every three-leaf restriction distinguishes crossing quartet splits. -/

namespace Cslib.Algorithms.Lean.BinaryAgreementSubtree.Tests

open Finset

private abbrev x (i : Fin 4) := FreeMagma.of i
private abbrev A := (x 0 * x 1) * (x 2 * x 3)
private abbrev B := (x 0 * x 2) * (x 1 * x 3)

-- Check the obstruction without using the optimality theorem or any table entry.
example : ∀ Y ∈ (univ : Finset (Fin 4)).powerset, Agrees A B Y → Y.card ≤ 2 := by
  unfold Agrees; decide

private def check : IO Unit := do
  unless (solve A B).card == 2 do throw (IO.userError "incompatible quartet roots")
  unless solve A ((x 3 * x 2) * (x 1 * x 0)) == univ do
    throw (IO.userError "child swaps are immaterial at every depth")
  unless (solve ((x 3 * x 0) * (x 1 * x 2)) (x 2 * x 1)) == {1,2} do
    throw (IO.userError "a whole root child may need to be skipped")
  unless solve (x 0) (x 3) == ∅ && solve (x 2) (x 2) == {2} do
    throw (IO.userError "disjoint and matching singleton cases")

#eval check

end Cslib.Algorithms.Lean.BinaryAgreementSubtree.Tests
