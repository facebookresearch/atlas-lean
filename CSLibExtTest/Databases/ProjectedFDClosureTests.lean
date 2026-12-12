/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.NormalForms

/-! Regression examples for the traces of closed attribute sets. -/

namespace Cslib.Databases.ProjectedFDClosureTests

private def chain : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩, ⟨{1}, {2}⟩}
private def kept : Finset (Fin 3) := {0, 2}

-- The full-schema closed set univ restricts to a closed set on the retained attributes.
example : attrClosure (projectFDs chain kept) kept = kept :=
  (projectFDs_saturated_iff (F := chain) (S := kept) (X := kept) subset_rfl).mpr
    ⟨Finset.univ, by decide, by decide⟩

-- Neither given FD stays inside kept, but the projected consequences still force 0 → 2.
example : ¬ (∃ Y : Finset (Fin 3), attrClosure chain Y = Y ∧ Y ∩ kept = {0}) := by
  intro h
  have hX : ({0} : Finset (Fin 3)) ⊆ kept := by decide
  have hfix := (projectFDs_saturated_iff (F := chain) hX).mpr h
  exact (by decide : attrClosure (projectFDs chain kept) {0} ≠ {0}) hfix

end Cslib.Databases.ProjectedFDClosureTests
