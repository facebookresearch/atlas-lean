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

/-! The ordinary CoEM lift of the supplied coalgebra negation preserves the doubled label
and flips the payload. The two paths of its coalgebra square are evaluated separately. -/

noncomputable section

open CategoryTheory Comonad
open MathlibExtTest.CategoryTheory.Comonad.CobarClients (G doubleLabel seven flip)

namespace CoEMNoninvertibleMorphismTests

private def changeAlong : CoEMBaseChange G G (𝟭 Type) where
  comparison := doubleLabel.toNatTrans
  counit_app := doubleLabel.app_ε
  comultiplication_app := doubleLabel.app_δ

-- The comparison cannot produce the odd label `1`.
example : ¬ IsIso (changeAlong.comparison.app Bool) := by
  intro h
  have hsurj := ((CategoryTheory.isIso_iff_bijective (changeAlong.comparison.app Bool)).mp h).2
  obtain ⟨p, hp⟩ := hsurj (1, true)
  change ℕ × Bool at p
  have hlabel := congrArg (fun q : ℕ × Bool ↦ q.1) hp
  change 2 * p.1 = 1 at hlabel
  omega

private abbrev transported := changeAlong.lift.obj seven
private abbrev lifted := changeAlong.lift.map flip

example : lifted.f false = true ∧ lifted.f true = false := ⟨rfl, rfl⟩

private abbrev coactThenMap := transported.a ≫ G.map lifted.f
private abbrev mapThenCoact := lifted.f ≫ transported.a

example : coactThenMap false = (14, true) ∧ coactThenMap true = (14, false) := ⟨rfl, rfl⟩
example : mapThenCoact false = (14, true) ∧ mapThenCoact true = (14, false) := ⟨rfl, rfl⟩

-- The untransported square retains the old label on the same input.
example : (seven.a ≫ G.map flip.f) true = (7, false) := rfl

end CoEMNoninvertibleMorphismTests
