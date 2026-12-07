/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.Hybrid

/-!
# Tests for hybrid modal logic

The two boxes can distinguish successors in the same frame. The tests also check singleton
nominals, substitution under the second box, and a formula separating the two frame classes.
-/

namespace Cslib.Modal.Hybrid

private def twoWorlds : Model Bool ℕ ℕ where
  frame :=
    { nonempty_world := ⟨false⟩
      rel := fun _ y ↦ y = true
      relH := fun _ y ↦ y = false }
  valuation := fun _ _ ↦ False
  name := fun _ ↦ true

example : twoWorlds.Satisfies false (.box (.nominal 0)) := fun _ h ↦ h

example : ¬twoWorlds.Satisfies false (.boxH (.nominal 0)) :=
  fun h ↦ Bool.false_ne_true (h false rfl)

-- Even with multiple names, each nominal is true at exactly one world.
example : ∃! x, twoWorlds.Satisfies x (.nominal 12) :=
  ⟨true, rfl, fun _ h ↦ h⟩

example : twoWorlds.Satisfies true (.nominal 0) ∧ twoWorlds.Satisfies true (.nominal 1) :=
  ⟨rfl, rfl⟩

private def replaceAtoms : ℕ → H₂ := fun _ ↦ .nominal 0

example : (Formula.boxH (.imp (.atom 7) (.nominal 11))).subst replaceAtoms =
    .boxH (.imp (.nominal 0) (.nominal 11)) := rfl

example : ¬(twoWorlds.revalue replaceAtoms).Satisfies false (.boxH (.atom 7)) :=
  fun h ↦ Bool.false_ne_true (h false rfl)

private def onlyWorld : Model Unit ℕ ℕ where
  frame :=
    { nonempty_world := ⟨()⟩
      rel := fun _ _ ↦ True
      relH := fun _ _ ↦ False }
  valuation := fun _ _ ↦ False
  name := fun _ ↦ ()

example : Formula.imp (.boxH .bot) (.box .bot) ∈ K45.{0} := imp_boxH_box_mem_K45 .bot

example : Formula.imp (.boxH .bot) (.box .bot) ∉ K.{0} := by
  intro h
  have botBox : onlyWorld.Satisfies () (.box .bot) :=
    h Unit onlyWorld () (fun _ hFalse ↦ hFalse)
  exact botBox () trivial

end Cslib.Modal.Hybrid
