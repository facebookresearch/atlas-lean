/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.PolynomialHierarchyCollapse
import CSLibExt.Complexity.KeyTheorems.PHCollapse

open Cslib.Complexity Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- The reduction can discard the input and all of its length: the witness bound after
-- composition need not be the bound the target uses at the original input length.
example (k : ℕ) {B : DecisionProblem} (hB : B ∈ SigmaK k) :
    (fun _ : List Bool => B []) ∈ SigmaK k :=
  sigmaK_of_polyManyOneRed ⟨fun _ => [], polyConst [], fun _ => rfl⟩ hB

-- An arbitrary member of the hierarchy's fourth level is contained in the second one
-- when a level-two language is complete, not merely when two adjacent levels coincide.
example {B : DecisionProblem} (hb : B ∈ SigmaK 2) (h : ∀ A ∈ PH, PolyManyOneRed A B) :
    SigmaK 4 ⊆ SigmaK 2 := by
  rw [← ph_eq_level_of_complete hb h]
  exact Set.subset_iUnion SigmaK 4

-- No complete member is possible in a hierarchy distinct from every finite level.
example (strict : ∀ k, PH ≠ SigmaK k) (B : DecisionProblem) (hb : B ∈ PH) :
    ¬ (∀ A ∈ PH, PolyManyOneRed A B) := by
  intro h
  obtain ⟨k, eq⟩ := exists_level_of_ph_complete ⟨B, hb, h⟩
  exact strict k eq
