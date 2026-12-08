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

-- The translation at a chosen index keeps falsity primitive.
example : (Formula.ofBasicAt true .bot : TestFormula) = .bot := rfl

-- A box translated at the second of two indices is the box at that index.
example (a : Bool) :
    (Formula.ofBasicAt true (.box (.atom a)) : TestFormula) = (Formula.atom a).box true := rfl

-- The index matters: the true index has no edges, the false index reaches `true` from `false`.
example : Satisfies twoWorlds false (Formula.ofBasicAt true (.box .bot)) := by
  rintro ⟨_, h, _⟩
  exact Bool.noConfusion h.1

example : ¬ Satisfies twoWorlds false (Formula.ofBasicAt false (.box .bot)) :=
  fun h ↦ h ⟨⟨true, Set.mem_univ _⟩, ⟨rfl, rfl, rfl⟩, not_false⟩

-- At the unit index the translation is the single-relation embedding.
example (φ : Cslib.Modal.Formula Bool) : Formula.ofBasicAt () φ = Formula.ofBasic φ := by
  induction φ with
  | atom | bot => rfl
  | imp φ ψ ihφ ihψ => simp only [Formula.ofBasicAt, Formula.ofBasic, ihφ, ihψ]
  | box φ ih => simp only [Formula.ofBasicAt, Formula.ofBasic, ih]

-- `false` sees only `true`; atoms name the world they hold at.
private def chain : RelModel Bool Unit Bool :=
  ⟨⟨false⟩, fun _ s t ↦ s = false ∧ t = true, fun s a ↦ s = a⟩

example : chain.rel () false true := ⟨rfl, rfl⟩

-- Deleting the survivor's only successor leaves it with no successor.
example : ∀ v, ¬ (chain.deletePoint true false Bool.noConfusion).rel ()
    ⟨false, Bool.noConfusion⟩ v := by
  rintro ⟨v, hv⟩ ⟨-, h⟩
  exact hv h

-- The survivor keeps its valuation.
example (a : Bool) :
    (chain.deletePoint true false Bool.noConfusion).valuation ⟨false, Bool.noConfusion⟩ a ↔
      chain.valuation false a := Iff.rfl

example : (chain.deletePoint true false Bool.noConfusion).valuation
    ⟨false, Bool.noConfusion⟩ false := rfl

-- A Kripke model's relation sits at every index.
example (i : Bool) : (RelModel.ofKripke oldModel : RelModel Unit Bool Unit).rel i = oldModel.rel :=
  rfl

-- With no indices, two Kripke models that differ only in their relations give the same model.
private def fullModel : Cslib.Modal.KripkeModel Unit Unit :=
  ⟨⟨()⟩, fun _ _ ↦ True, fun _ _ ↦ True⟩

example : (RelModel.ofKripke oldModel : RelModel Unit Empty Unit) =
    RelModel.ofKripke fullModel := by
  simp only [RelModel.ofKripke, RelModel.mk.injEq]
  exact ⟨funext fun i ↦ i.elim, rfl⟩

end StepwiseRemovalTest
