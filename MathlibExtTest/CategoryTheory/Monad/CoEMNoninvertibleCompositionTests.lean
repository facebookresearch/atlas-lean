/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.CoEilenbergMooreBaseChange
import MathlibExtTest.CategoryTheory.Comonad.CobarClients
import Mathlib.CategoryTheory.Types.Basic

/-! The coaction of the supplied labelled coalgebra detects either omitted comparison
when doubling and quadrupling are composed. The two scalings commute. -/

noncomputable section

open CategoryTheory Comonad
open MathlibExtTest.CategoryTheory.Comonad.CobarClients (G doubleLabel seven)

namespace CoEMNoninvertibleCompositionTests

private abbrev quadrupleLabel : G ⟶ G := doubleLabel ≫ doubleLabel

private def changeAlong (h : G ⟶ G) : CoEMBaseChange G G (𝟭 Type) where
  comparison := h.toNatTrans
  counit_app := h.app_ε
  comultiplication_app := h.app_δ

private abbrev twice := changeAlong doubleLabel
private abbrev fourTimes := changeAlong quadrupleLabel

-- Neither comparison component has a preimage of the odd label `1`.
example : ¬ IsIso (twice.comparison.app Bool) := by
  intro h
  have hsurj := ((CategoryTheory.isIso_iff_bijective (twice.comparison.app Bool)).mp h).2
  obtain ⟨p, hp⟩ := hsurj (1, true)
  change ℕ × Bool at p
  have hlabel := congrArg (fun q : ℕ × Bool ↦ q.1) hp
  change 2 * p.1 = 1 at hlabel
  omega

example : ¬ IsIso (fourTimes.comparison.app Bool) := by
  intro h
  have hsurj := ((CategoryTheory.isIso_iff_bijective (fourTimes.comparison.app Bool)).mp h).2
  obtain ⟨p, hp⟩ := hsurj (1, true)
  change ℕ × Bool at p
  have hlabel := congrArg (fun q : ℕ × Bool ↦ q.1) hp
  change 2 * (2 * p.1) = 1 at hlabel
  omega

private abbrev direct := (twice.comp fourTimes).lift
private abbrev successive := twice.lift ⋙ fourTimes.lift

example : (direct.obj seven).a true = (56, true) := rfl
example : (successive.obj seven).a true = (56, true) := rfl
example : (direct.obj seven).a false = (56, false) := rfl
example : (successive.obj seven).a false = (56, false) := rfl

example : (fourTimes.lift.obj seven).a true = (28, true) := rfl
example : (twice.lift.obj seven).a true = (14, true) := rfl

example : direct ≅ successive := twice.liftCompIso fourTimes

end CoEMNoninvertibleCompositionTests
