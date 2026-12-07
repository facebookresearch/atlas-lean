/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMComonadResolutionNaturality
import all MathlibExt.CategoryTheory.Monad.BarEMComonadResolution
import Mathlib.CategoryTheory.Monad.Types

/-!
# Naturality on pointed `Option` algebras

Boolean negation changes the distinguished point from `true` to `false`. In degree one the
induced map preserves both option layers and negates a present Boolean.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite SimplicialObject.Augmented

namespace BarEMComonadResolutionNaturalityTest

private abbrev O : Monad Type := ofTypeMonad Option

private def pointed (p : Bool) : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD p
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private def neg : pointed true ⟶ pointed false where
  f := ↾Bool.not
  h := by ext x; cases x <;> rfl

private abbrev oldMap := (whiskeringObj _ _ emEvalAlgebra).map (emHom neg)
private abbrev nativeMap := Comonad.resolutionHom O.adj.toComonad neg
private abbrev sourceComparison := emEvaluatedAugmentedComonadResolutionIso (pointed true)
private abbrev targetComparison := emEvaluatedAugmentedComonadResolutionIso (pointed false)
private abbrev degreeOne := op (SimplexCategory.mk 1)
private abbrev Nested := Option (Option Bool)

private theorem oldDegree : (oldMap.left.app degreeOne).f =
    (↾fun x : Nested ↦ x.map (Option.map Bool.not)) := by
  unfold oldMap
  rw [whiskeringObj_map_left_app_mk, emHom_left, twoSidedBarHom_app_op_mk]
  change (((barMap (𝟙 emRightModule) (algebraLeftModuleHom neg) 1).app ⟨PUnit.unit⟩).f :
    Nested ⟶ Nested) = _
  rw [barMap_app]
  change ((O.free.map ((monadPow O 1).map neg.f) ≫ 𝟙 _).f : Nested ⟶ Nested) = _
  rw [Category.comp_id]
  rfl

private theorem nativeDegree : (nativeMap.left.app degreeOne).f =
    (↾fun x : Nested ↦ x.map (Option.map Bool.not)) := by
  unfold nativeMap
  rw [Comonad.resolutionHom_left_app]
  rfl

example : (targetComparison.hom.left.app degreeOne).f
        ((oldMap.left.app degreeOne).f (some (some true))) = some (some false) ∧
    (nativeMap.left.app degreeOne).f
        ((sourceComparison.hom.left.app degreeOne).f (some (some true))) = some (some false) := by
  rw [oldDegree, nativeDegree]
  exact ⟨rfl, rfl⟩

example : (targetComparison.hom.left.app degreeOne).f
        ((oldMap.left.app degreeOne).f (some (some false))) = some (some true) ∧
    (nativeMap.left.app degreeOne).f
        ((sourceComparison.hom.left.app degreeOne).f (some (some false))) = some (some true) := by
  rw [oldDegree, nativeDegree]
  exact ⟨rfl, rfl⟩

example : (targetComparison.inv.left.app degreeOne).f
        ((nativeMap.left.app degreeOne).f (some (some false))) = some (some true) ∧
    (oldMap.left.app degreeOne).f
        ((sourceComparison.inv.left.app degreeOne).f (some (some false))) = some (some true) := by
  rw [oldDegree, nativeDegree]
  exact ⟨rfl, rfl⟩

example : (targetComparison.inv.left.app degreeOne).f
        ((nativeMap.left.app degreeOne).f (some none)) = some none ∧
    (oldMap.left.app degreeOne).f
        ((sourceComparison.inv.left.app degreeOne).f (some none)) = some none := by
  rw [oldDegree, nativeDegree]
  exact ⟨rfl, rfl⟩

example : targetComparison.hom.right.f (oldMap.right.f true) = false ∧
    nativeMap.right.f (sourceComparison.hom.right.f true) = false :=
  ⟨rfl, rfl⟩

example : targetComparison.inv.right.f (nativeMap.right.f false) = true ∧
    oldMap.right.f (sourceComparison.inv.right.f false) = true :=
  ⟨rfl, rfl⟩

example : oldMap ≫ targetComparison.hom = sourceComparison.hom ≫ nativeMap :=
  emEvaluatedAugmentedComonadResolutionIso_naturality neg

end BarEMComonadResolutionNaturalityTest
