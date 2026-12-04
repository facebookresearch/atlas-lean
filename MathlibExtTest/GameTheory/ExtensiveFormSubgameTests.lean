/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormSubgame
import Mathlib.Data.Fintype.Pi

/-!
# Occurrence and subgame-root regressions

* A cell repeated along one path: the whole game cuts no cell, yet its root is not a singleton
  entry, and the repeated occurrence is not a subgame root.
* A singleton entry whose subtree reaches a cell shared with a history outside it: singleton
  entry holds, the no-cut condition fails, so the entry is not a subgame root.
* Two terminal histories with equal payoffs are different occurrences.
* One shared binary cell allows two complete plans; two split binary cells allow four.
-/

open MathlibExt.GameTheory ExtensiveFormGame

namespace ExtensiveFormSubgameTests

private abbrev Cells : Fin 2 → Type := fun _ => Bool
private abbrev Acts : ∀ i, Cells i → Type := fun _ _ => Bool
private abbrev Game := ExtensiveFormGame (Fin 2) Cells Acts

private def zeroLeaf : Game := .terminal fun _ => 0

/-! ## A cell repeated along one path -/

private def driverTail : Game := .decision 1 false fun _ => zeroLeaf

private def driverNext : Bool → Game
  | false => zeroLeaf
  | true => driverTail

private def driver : Game := .decision 1 false driverNext

private def driverRepeat : driver.Occurrence := some ⟨true, none⟩

private theorem driver_sameCell : driver.SameCell driver.root driverRepeat :=
  ⟨⟨1, false⟩, rfl, rfl⟩

-- The whole game cuts no cell and is a subgame.
example : driver.NoCellCut driver.root := driver.noCellCut_root
example : driver.IsSubgameRoot driver.root := driver.isSubgameRoot_root

-- Its root nevertheless shares its cell with a later occurrence on the same path.
example : ¬ driver.IsSingletonEntry driver.root := by
  intro h
  have h' := h driverRepeat driver_sameCell
  cases h'

-- The later occurrence cuts its cell, since the root is a cell-mate not below it.
example : ¬ driver.NoCellCut driverRepeat := by
  intro h
  obtain ⟨s, hs⟩ := h.isBelow_of_sameCell driver_sameCell.symm
  cases hs

example : ¬ driver.IsSubgameRoot driverRepeat := by
  rintro (h | ⟨h, -⟩)
  · cases h
  · have h' := h driver.root driver_sameCell.symm
    cases h'

-- The two terminal histories pay alike but are different occurrences.
private def stopLeaf : driver.Leaf := ⟨false, PUnit.unit⟩
private def lateLeaf : driver.Leaf := ⟨true, ⟨true, PUnit.unit⟩⟩

example : driver.leafPayoff stopLeaf = driver.leafPayoff lateLeaf := rfl

example : driver.leafOccurrence stopLeaf ≠ driver.leafOccurrence lateLeaf := fun h =>
  Bool.false_ne_true (congrArg Sigma.fst (driver.leafOccurrence_injective h))

example : driver.subtreeAt (driver.leafOccurrence lateLeaf) = .terminal fun _ => 0 :=
  driver.subtreeAt_leafOccurrence lateLeaf

/-! ## A singleton entry that cuts a cell -/

/-- Player 0 moves at cell `true` without knowing whether player 1 moved first. -/
private def late : Game := .decision 0 true fun _ => zeroLeaf

/-- Player 1's only decision. -/
private def probe : Game := .decision 1 false fun _ => late

private def cutNext : Bool → Game
  | false => probe
  | true => late

private def cutGame : Game := .decision 0 false cutNext

private def probeOcc : cutGame.Occurrence := some ⟨false, none⟩
private def lateBelow : cutGame.Occurrence := some ⟨false, some ⟨false, none⟩⟩
private def lateOutside : cutGame.Occurrence := some ⟨true, none⟩

private theorem probe_isSingletonEntry : cutGame.IsSingletonEntry probeOcc := by
  rintro o ⟨x, hx, hx'⟩
  obtain rfl : (⟨1, false⟩ : Σ i, Cells i) = x := Option.some.inj hx
  rcases o with _ | ⟨_ | _, o⟩
  · cases hx'
  · rcases o with _ | ⟨_ | _, o⟩
    · rfl
    · rcases o with _ | ⟨_ | _, ⟨⟩⟩ <;> cases hx'
    · rcases o with _ | ⟨_ | _, ⟨⟩⟩ <;> cases hx'
  · rcases o with _ | ⟨_ | _, ⟨⟩⟩ <;> cases hx'

private theorem late_sameCell : cutGame.SameCell lateBelow lateOutside :=
  ⟨⟨0, true⟩, rfl, rfl⟩

private theorem not_noCellCut_probe : ¬ cutGame.NoCellCut probeOcc := by
  intro h
  obtain ⟨s, hs⟩ := h lateBelow lateOutside ⟨some ⟨false, none⟩, rfl⟩ late_sameCell
  exact Bool.false_ne_true (congrArg Sigma.fst (Option.some.inj hs))

example : ¬ cutGame.IsSubgameRoot probeOcc := by
  rintro (h | ⟨-, h⟩)
  · cases h
  · exact not_noCellCut_probe h

/-! ## Counting complete plans -/

-- One binary information cell shared by two hidden states: two complete plans.
example : Fintype.card (PureStrategy (fun (_ : Unit) (_ : Unit) => Bool) ()) = 2 := by
  simp

-- Two split binary information cells: four complete plans.
example : Fintype.card (PureStrategy (fun (_ : Unit) (_ : Bool) => Bool) ()) = 4 := by
  simp

-- A plan cannot answer differently at two histories of the same cell.
example (σ : PureStrategy (fun (_ : Unit) (_ : Unit) => Bool) ()) :
    ¬ (σ () = false ∧ σ () = true) := by
  rintro ⟨h0, h1⟩
  exact Bool.false_ne_true (h0.symm.trans h1)

end ExtensiveFormSubgameTests

#print axioms MathlibExt.GameTheory.ExtensiveFormGame.leafOccurrence_injective
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.subtreeAt_graft
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.subtreeAt_leafOccurrence
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.isBelow_root
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.NoCellCut.isBelow_of_sameCell
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.IsPerfectInformation.isSubgameRoot
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.IsSubgamePerfect.isNash
