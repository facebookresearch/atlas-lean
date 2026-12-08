/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor

/-! At rank one an arrow between chosen powers is recovered by precomposing with the
original singleton lift and postcomposing with the original coordinate projection. -/

noncomputable section

open CategoryTheory Limits

namespace ModuleFinitePowerFunctorFullTest

open ModuleObjCat.FinitePower
open ModuleFinitePowerFunctorTest (A Z terminalZ Token token)

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev rankOne := powerFunctor Z terminalZ 1
private abbrev IntegerModule := ModuleObjCat (C := Type) ℤ

private abbrev proj (M : IntegerModule) : rankOne.obj M ⟶ M := projection M Z 1 0

private def incl (M : IntegerModule) : M ⟶ rankOne.obj M :=
  moduleLift M Z terminalZ 1 (fun _ ↦ 𝟙 M)

private theorem incl_proj (M : IntegerModule) : incl M ≫ proj M = 𝟙 M := by
  apply ModuleObjCat.hom_ext
  change (moduleLift M Z terminalZ 1 (fun _ ↦ 𝟙 M)).hom ≫ (proj M).hom = _
  rw [moduleLift_hom, carrierLift_projection]

private theorem proj_incl (M : IntegerModule) : proj M ≫ incl M = 𝟙 (rankOne.obj M) := by
  apply (moduleIsLimit M Z terminalZ 1).hom_ext
  rintro ⟨i⟩
  have index : i = 0 := Subsingleton.elim _ _
  subst i
  change (proj M ≫ incl M) ≫ proj M = (𝟙 _) ≫ proj M
  rw [Category.assoc, incl_proj, Category.comp_id, Category.id_comp]

private def recover {M N : IntegerModule} (g : rankOne.obj M ⟶ rankOne.obj N) : M ⟶ N :=
  incl M ≫ g ≫ proj N

private theorem map_recover {M N : IntegerModule} (g : rankOne.obj M ⟶ rankOne.obj N) :
    rankOne.map (recover g) = g := by
  apply (moduleIsLimit N Z terminalZ 1).hom_ext
  rintro ⟨i⟩
  have index : i = 0 := Subsingleton.elim _ _
  subst i
  change rankOne.map (recover g) ≫ proj N = g ≫ proj N
  rw [powerFunctor_map_projection]
  change proj M ≫ incl M ≫ g ≫ proj N = g ≫ proj N
  exact (Category.assoc (proj M) (incl M) (g ≫ proj N)).symm.trans
    ((congrArg (fun k : rankOne.obj M ⟶ rankOne.obj M ↦ k ≫ g ≫ proj N)
      (proj_incl M)).trans (Category.id_comp _))

example : rankOne.Full where
  map_surjective g := ⟨recover g, map_recover g⟩

private def supplied : rankOne.obj A ⟶ rankOne.obj A :=
  ModuleObjCat.Hom.ofPointLaws (↾fun p : ℤ × Token ↦ (p.1 * (-3), token))
    (by
      intro T x y
      apply ConcreteCategory.ext_apply
      intro t
      let a : ℤ × Token := x t
      let b : ℤ × Token := y t
      change ((a.1 + b.1) * (-3 : ℤ), token) = (a.1 * (-3) + b.1 * (-3), token)
      exact Prod.ext (add_mul _ _ _) rfl)
    (by
      intro T r x
      apply ConcreteCategory.ext_apply
      intro t
      let scalar : ℤ := r t
      let a : ℤ × Token := x t
      change ((scalar * a.1) * (-3 : ℤ), token) = (scalar * (a.1 * (-3)), token)
      exact Prod.ext (mul_assoc _ _ _) rfl)

private def readAt (g : rankOne.obj A ⟶ rankOne.obj A) (x : ℤ) : ℤ × Bool :=
  let output : ℤ × Token := g.hom (x, token)
  ((proj A).hom output, output.2.val)

example : (incl A).hom (5 : ℤ) = ((5 : ℤ), token) ∧
    (incl A).hom (-4 : ℤ) = ((-4 : ℤ), token) ∧
    (recover supplied).hom (5 : ℤ) = (-15 : ℤ) ∧
    (recover supplied).hom (-4 : ℤ) = (12 : ℤ) :=
  ⟨rfl, rfl, rfl, rfl⟩

example : readAt supplied 5 = (-15, true) ∧ readAt supplied (-4) = (12, true) ∧
    readAt (rankOne.map (recover supplied)) 5 = (-15, true) ∧
    readAt (rankOne.map (recover supplied)) (-4) = (12, true) :=
  ⟨rfl, rfl, rfl, rfl⟩

example : rankOne.map (recover supplied) = supplied := map_recover supplied

end ModuleFinitePowerFunctorFullTest
