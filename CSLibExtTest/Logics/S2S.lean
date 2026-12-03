/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.S2S

namespace Cslib.Logic.S2S.Tests

-- Use a nonempty source and an unequal edge bit, so this detects prepending instead of appending.
example : Successor false [true] [true, false] := successor_iff.mpr rfl

example : ¬Successor false [true] [false, true] := by
  rw [successor_iff]
  decide

example : ¬Successor false [true] [true, true] := by
  rw [successor_iff]
  decide

-- Every node has its own right child. The old node is at slot one, not at slot zero.
example : (.allNode (.exNode (.succ true 1 0)) : Sentence) ∈ theory := by
  rw [mem_theory, Formula.realize_allNode]
  intro w
  rw [Formula.realize_exNode]
  refine ⟨w ++ [true], ?_⟩
  rw [Formula.realize_succ, successor_iff]
  simp

-- There is no single node equal to both the root and a nonroot node.
example : (.neg (.exNode (.allNode (.eq 1 0))) : Sentence) ∈ theory := by
  rw [mem_theory, Formula.realize_neg, Formula.realize_exNode]
  rintro ⟨u, h⟩
  have hu : ∀ w : Node, u = w := by
    intro w
    have hw := Formula.realize_eq.mp (Formula.realize_allNode.mp h w)
    simpa using hw
  cases (hu []).symm.trans (hu [true])

-- This sentence requires a single set containing the entire infinite tree.
example : (.exSet (.allNode (.mem 0 0)) : Sentence) ∈ theory := by
  rw [mem_theory, Formula.realize_exSet]
  refine ⟨Set.univ, ?_⟩
  rw [Formula.realize_allNode]
  intro w
  rw [Formula.realize_mem]
  exact Set.mem_univ _

-- An existential binder may fill the new set slot but cannot overwrite the old set.
example : (Formula.exSet (.mem 0 0) : Formula 1 1).Realize (fun _ => []) (fun _ => ∅) := by
  rw [Formula.realize_exSet]
  refine ⟨Set.univ, ?_⟩
  rw [Formula.realize_mem]
  exact Set.mem_univ _

example : ¬(Formula.exSet (.mem 0 1) : Formula 1 1).Realize (fun _ => []) (fun _ => ∅) := by
  rw [Formula.realize_exSet]
  rintro ⟨U, h⟩
  have hmem := Formula.realize_mem.mp h
  exact hmem

example : ¬(Formula.allSet (.mem 0 0) : Formula 1 0).Realize (fun _ => []) Fin.elim0 := by
  rw [Formula.realize_allSet]
  intro h
  exact Formula.realize_mem.mp (h ∅)

private def assignment (i : Fin 2) : Set Node :=
  if i = 0 then {w | w = [false]} else {w | w = [true]}

example : toLabels assignment [false] 0 = true := by
  apply toLabels_eq_true.mpr
  simp [assignment, Set.mem_ofPred_eq]

example : ¬toLabels assignment [false] 1 = true := by
  rw [toLabels_eq_true]
  simp [assignment, Set.mem_ofPred_eq]

-- Read both directions of the equivalence from an importing module, not its private body.
example : assignmentEquivLabeling 2 assignment [false] 0 = true := by
  rw [assignmentEquivLabeling_apply, toLabels_eq_true]
  simp [assignment, Set.mem_ofPred_eq]

example : ¬assignmentEquivLabeling 2 assignment [false] 1 = true := by
  rw [assignmentEquivLabeling_apply, toLabels_eq_true]
  simp [assignment, Set.mem_ofPred_eq]

-- An independent label has slot one true only at the root, and slot zero false everywhere.
private def label (w : Node) (i : Fin 2) : Bool := decide (w = [] ∧ i = 1)

example : [] ∈ (assignmentEquivLabeling 2).symm label 1 := by
  rw [assignmentEquivLabeling_symm_apply, mem_ofLabels]
  decide

example : [] ∉ (assignmentEquivLabeling 2).symm label 0 := by
  rw [assignmentEquivLabeling_symm_apply, mem_ofLabels]
  decide

example : label ∈ (Formula.exNode (.mem 0 1)).treeLanguage := by
  rw [Formula.mem_treeLanguage, Formula.realize_exNode]
  refine ⟨[], ?_⟩
  rw [Formula.realize_mem, mem_ofLabels]
  decide

example : label ∉ (Formula.exNode (.mem 0 0)).treeLanguage := by
  rw [Formula.mem_treeLanguage, Formula.realize_exNode]
  rintro ⟨w, h⟩
  rw [Formula.realize_mem, mem_ofLabels] at h
  simp [label] at h

end Cslib.Logic.S2S.Tests
