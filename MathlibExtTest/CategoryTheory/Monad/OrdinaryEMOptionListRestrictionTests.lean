/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
import all MathlibExtTest.CategoryTheory.Monad.BarChange

/-! Restrict the free List algebra along the noninvertible monad morphism `Option.toList`.
The resulting Option algebra sends failure to the empty word and success to its payload. -/

noncomputable section

open CategoryTheory Monad
open CategoryTheory.Monad.BarChangeClient (optionMonad listMonad optionToList)

namespace OrdinaryEMOptionListRestrictionTests

private def restrict : EMBaseChange listMonad optionMonad (𝟭 Type) where
  comparison := optionToList.toNatTrans
  unit_app := optionToList.app_η
  multiplication_app X := (optionToList.app_μ X).trans (Category.assoc _ _ _)

private abbrev original := listMonad.free.obj ℕ
private abbrev restricted := restrict.lift.obj original

-- The original List action concatenates blocks, including the empty block.
example : original.a [[3, 5], [], [8]] = [3, 5, 8] := rfl

example : restricted.a none = [] := rfl
example : restricted.a (some [8, 3, 5]) = [8, 3, 5] := rfl

private abbrev relabel : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ 2 * n + 1
private abbrev originalMap := listMonad.free.map relabel
private abbrev restrictedMap := restrict.lift.map originalMap

-- The same nonidentity algebra morphism acts letterwise after restriction.
example : originalMap.f [8, 3] = [17, 7] := rfl
example : restrictedMap.f [3, 8, 5] = [7, 17, 11] := rfl

-- Evaluate the two action-map routes separately on both branches of Option.
example : (restricted.a ≫ restrictedMap.f) none = [] := rfl
example : (optionMonad.map restrictedMap.f ≫ restricted.a) none = [] := rfl
example : (restricted.a ≫ restrictedMap.f) (some [5, 3, 8]) = [11, 7, 17] := rfl
example : (optionMonad.map restrictedMap.f ≫ restricted.a) (some [5, 3, 8]) = [11, 7, 17] := rfl

end OrdinaryEMOptionListRestrictionTests
