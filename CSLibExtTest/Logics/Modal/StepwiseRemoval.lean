/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.StepwiseRemoval

namespace StepwiseRemovalTest

open Cslib.Modal.StepwiseRemoval

private abbrev TestFormula := Formula Bool Bool

-- The false index reaches the other world from false; the true index has no edges.
private def twoWorlds : Model Bool Bool Bool :=
  ⟨⟨fun i s ts ↦ i = false ∧ s = false ∧ ts PUnit.unit = true⟩, fun s a ↦ s = a⟩

example : Satisfies twoWorlds false (.dia false (.atom true)) :=
  ⟨⟨true, Set.mem_univ _⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

example : ¬ Satisfies twoWorlds false (.dia true (.atom true)) := by
  rintro ⟨_, h, _⟩
  exact Bool.noConfusion h.1

-- Disjunction at the current world needs just one true alternative.
example : Satisfies twoWorlds false (.or (.atom true) (.atom false)) := Or.inr rfl

example : ¬ Satisfies twoWorlds false (.or (.atom true) .bot) :=
  fun h ↦ h.elim Bool.noConfusion id

-- The guard holds at the deleted world; the postcondition holds at the original world.
example : Satisfies twoWorlds false (.remove (.atom true) (.atom false)) :=
  ⟨⟨true, Set.mem_univ _⟩, Bool.noConfusion, rfl, rfl⟩

example : ¬ Satisfies twoWorlds false (.remove (.atom false) Formula.top) := by
  rintro ⟨t, hne, hlabel, _⟩
  exact hne hlabel

-- Deleting the only successor changes modal truth, not just the possible deletion witnesses.
example : Satisfies twoWorlds false (.remove (.atom true) (.neg (.dia false (.atom true)))) := by
  refine ⟨⟨true, Set.mem_univ _⟩, Bool.noConfusion, rfl, ?_⟩
  rintro ⟨v, _, hv⟩
  exact v.property.2 hv

example : ¬ Satisfies twoWorlds false (.remove (.atom true) (.dia false (.atom true))) := by
  rintro ⟨t, _, ht, v, _, hv⟩
  exact v.property.2 (hv.trans ht.symm)

-- Nested deletions cannot choose the same victim twice.
example : ¬ Satisfies twoWorlds false (.remove Formula.top (.remove Formula.top Formula.top)) := by
  rintro ⟨⟨t, _⟩, ht, _, ⟨v, hv⟩, hne, _, _⟩
  cases t <;> cases v
  · exact ht rfl
  · exact ht rfl
  · exact hne rfl
  · exact hv.2 rfl

-- Deleting a world does not require that it be accessible from the current world.
private def discrete : Model Bool Bool Bool := ⟨⟨fun _ _ _ ↦ False⟩, fun s a ↦ s = a⟩

example : Satisfies discrete false (Formula.difference (.atom true)) :=
  ⟨⟨true, Set.mem_univ _⟩, Bool.noConfusion, rfl, not_false⟩

-- Removing just one of two eligible worlds leaves another eligible world.
private def threeWorlds : Model (Fin 3) Unit Unit :=
  ⟨⟨fun _ _ _ ↦ False⟩, fun s _ ↦ s ≠ 0⟩

example : Satisfies threeWorlds 0 (.remove (.atom ()) (.remove (.atom ()) Formula.top)) := by
  refine ⟨⟨1, Set.mem_univ _⟩, by decide, (by decide : (1 : Fin 3) ≠ 0), ?_⟩
  exact ⟨⟨2, Set.mem_univ _, by decide⟩, by decide, (by decide : (2 : Fin 3) ≠ 0), not_false⟩

-- The universal dual is vacuous if no allowed victim satisfies the guard.
example : Satisfies twoWorlds false ((Formula.atom false : TestFormula).allRemovals .bot) := by
  intro h
  obtain ⟨t, hne, ht, _⟩ := h
  exact hne ht

example : ¬ Satisfies twoWorlds false ((Formula.atom true : TestFormula).allRemovals .bot) := by
  intro h
  exact h ⟨⟨true, Set.mem_univ _⟩, Bool.noConfusion, rfl, not_false⟩

private def oldModel : Cslib.Modal.KripkeModel Unit Unit :=
  ⟨⟨()⟩, fun _ _ ↦ False, fun _ _ ↦ True⟩

example : Satisfies (ofKripke oldModel) () (Formula.ofBasic (.box .bot)) :=
  (satisfies_ofBasic oldModel () (.box .bot)).mpr (fun _ h ↦ h)

example : Satisfiable.{0, 0, 0} (.atom () : Formula Unit Unit) :=
  ⟨Unit, ofKripke oldModel, (), trivial⟩

example : ¬ Satisfiable.{0, 0, 0} (.bot : Formula Unit Unit) := by
  rintro ⟨_, _, _, h⟩
  exact h

end StepwiseRemovalTest
