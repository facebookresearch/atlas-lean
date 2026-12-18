/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FDSaturatedUnion
import Mathlib.Data.Fintype.Fin

/-!
# Tests for saturated sets under a union of FD theories

The two theories contain respectively 0 → 1 and 1 → 2. Together they propagate 0 to 2,
although neither theory does so alone.
-/

namespace Cslib.Databases.FDSaturatedUnionTests

private def leftFDs : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩}

private def rightFDs : Finset (FD (Fin 3)) := {⟨{1}, {2}⟩}

example : attrClosure (leftFDs ∪ rightFDs) {1, 2} = {1, 2} :=
  (attrClosure_union_eq_self_iff leftFDs rightFDs {1, 2}).mpr ⟨by decide, by decide⟩

example : attrClosure (leftFDs ∪ rightFDs) {0, 1} ≠ {0, 1} := by
  intro h
  have hRight := ((attrClosure_union_eq_self_iff leftFDs rightFDs {0, 1}).mp h).2
  exact (by decide : attrClosure rightFDs {0, 1} ≠ {0, 1}) hRight

example : attrClosure (leftFDs ∪ rightFDs) {0} = {0, 1, 2} := by decide

example : attrClosure leftFDs {0} ∪ attrClosure rightFDs {0} = {0, 1} := by decide

end Cslib.Databases.FDSaturatedUnionTests
