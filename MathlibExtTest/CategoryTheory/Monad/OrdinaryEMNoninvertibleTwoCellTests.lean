/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
import all MathlibExtTest.CategoryTheory.Monad.BarChange
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Types.Basic

/-! A single ordinary Eilenberg–Moore two-cell between constant carriers with
noninvertible comparisons. The constant carriers isolate the comparison square
from any dependence on the source algebra. -/

noncomputable section

open CategoryTheory Monad
open CategoryTheory.Monad.BarChangeClient (optionMonad listMonad optionToList)

namespace OrdinaryEMNoninvertibleTwoCellTests

private def restrict : EMBaseChange listMonad optionMonad (𝟭 Type) where
  comparison := optionToList.toNatTrans
  unit_app := optionToList.app_η
  multiplication_app X := (optionToList.app_μ X).trans (Category.assoc _ _ _)

private abbrev source := listMonad.free.obj Bool
private abbrev target := listMonad.free.obj (Option Bool)
private abbrev tagged := restrict.lift.map (listMonad.free.map (optionMonad.η.app Bool))
private abbrev sourceOption := restrict.lift.obj source
private abbrev targetOption := restrict.lift.obj target

private def constantComparison (A : optionMonad.Algebra) :
    EMBaseChange listMonad optionMonad ((Functor.const Type).obj A.A) where
  comparison :=
    { app := fun _ ↦ A.a
      naturality := by
        intro X Y f
        change optionMonad.map (𝟙 A.A) ≫ A.a = A.a ≫ 𝟙 A.A
        rw [optionMonad.map_id, Category.id_comp, Category.comp_id] }
  unit_app _ := A.unit
  multiplication_app _ := by
    change optionMonad.μ.app A.A ≫ A.a = optionMonad.map A.a ≫ A.a ≫ 𝟙 A.A
    rw [Category.comp_id]
    exact A.assoc

private abbrev M := constantComparison sourceOption
private abbrev N := constantComparison targetOption

private def cell : EMBaseChange.TwoCell M N where
  carrier := (Functor.const Type).map tagged.f
  compatibility_app _ := tagged.h

-- `none` and `some []` are distinct inputs with the same image on both carriers.
example : ¬ IsIso (M.comparison.app Bool) := by
  intro h
  have hinj := ((CategoryTheory.isIso_iff_bijective (M.comparison.app Bool)).mp h).1
  have heq : M.comparison.app Bool none = M.comparison.app Bool (some []) := rfl
  have hcollision : (none : Option (List Bool)) = some [] := hinj heq
  cases hcollision

example : ¬ IsIso (N.comparison.app Bool) := by
  intro h
  have hinj := ((CategoryTheory.isIso_iff_bijective (N.comparison.app Bool)).mp h).1
  have heq : N.comparison.app Bool none = N.comparison.app Bool (some []) := rfl
  have hcollision : (none : Option (List (Option Bool))) = some [] := hinj heq
  cases hcollision

private abbrev lifted := cell.lift.app source
private abbrev afterAction := (M.lift.obj source).a ≫ lifted.f
private abbrev beforeAction := optionMonad.map lifted.f ≫ (N.lift.obj source).a

example : lifted.f [false, true, false] = [some false, some true, some false] := rfl

example : afterAction none = [] := rfl
example : beforeAction none = [] := rfl
example : afterAction (some [false, true, false]) = [some false, some true, some false] := rfl
example : beforeAction (some [false, true, false]) = [some false, some true, some false] := rfl

end OrdinaryEMNoninvertibleTwoCellTests
