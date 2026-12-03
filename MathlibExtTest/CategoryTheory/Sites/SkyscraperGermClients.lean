/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import MathlibExt.CategoryTheory.Sites.Point.SkyscraperGerms
import Mathlib.CategoryTheory.Sites.Point.Presheaf
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Nonzero germ coordinates on a discrete two-object site

At the point corresponding to the first object of the discrete two-object site with the
bottom topology, the stalk of the constant integer sheaf is its integer value. Projecting
the skyscraper-adjunction unit at the identity-fiber element and then applying this native
stalk coordinate sends each integer to itself. In particular the germ of one is nonzero.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace MathlibExtTest.SkyscraperGerm

abbrev C := Discrete Bool
abbrev U : C := Discrete.mk false
abbrev J : GrothendieckTopology C := ⊥
abbrev Q : Sheaf J (Type 0) :=
  ⟨(Functor.const Cᵒᵖ).obj ℤ, Presheaf.isSheaf_bot _⟩

abbrev Φ : J.Point := GrothendieckTopology.pointBot.{0} U
def z : Φ.fiber.obj U := shrinkYonedaObjObjEquiv.symm (𝟙 U)

def coordinate : Φ.sheafFiber.obj Q ≅ ℤ :=
  (GrothendieckTopology.pointBotPresheafFiberIso U (Type 0)).app Q.obj

lemma germ_coordinate : Φ.toPresheafFiber U z Q.obj ≫ coordinate.hom = 𝟙 ℤ := by
  change coordinate.inv ≫ coordinate.hom = 𝟙 ℤ
  exact coordinate.inv_hom_id

lemma unit_coordinate (n : ℤ) :
    (((Φ.skyscraperSheafAdjunction.unit.app Q).hom.app (op U) ≫
      Pi.π (fun (_ : Φ.fiber.obj U) => Φ.sheafFiber.obj Q) z) ≫ coordinate.hom) n = n := by
  have h := GrothendieckTopology.Point.skyscraperSheafAdjunction_unit_app_π Φ Q U z
  have ht :
      ((Φ.skyscraperSheafAdjunction.unit.app Q).hom.app (op U) ≫
        Pi.π (fun (_ : Φ.fiber.obj U) => Φ.sheafFiber.obj Q) z) ≫ coordinate.hom = 𝟙 ℤ :=
    (congrArg (fun g : ℤ ⟶ Φ.sheafFiber.obj Q => g ≫ coordinate.hom) h).trans
      germ_coordinate
  exact ConcreteCategory.congr_hom ht n

example :
    (((Φ.skyscraperSheafAdjunction.unit.app Q).hom.app (op U) ≫
      Pi.π (fun (_ : Φ.fiber.obj U) => Φ.sheafFiber.obj Q) z) ≫ coordinate.hom) (7 : ℤ) = 7 :=
  unit_coordinate 7

example : (Φ.toPresheafFiber U z Q.obj) (1 : ℤ) ≠ (Φ.toPresheafFiber U z Q.obj) (0 : ℤ) := by
  intro h
  have he := congrArg coordinate.hom h
  have h₁ := ConcreteCategory.congr_hom germ_coordinate (1 : ℤ)
  have h₀ := ConcreteCategory.congr_hom germ_coordinate (0 : ℤ)
  have hbad : (1 : ℤ) = 0 := h₁.symm.trans (he.trans h₀)
  exact one_ne_zero hbad

end MathlibExtTest.SkyscraperGerm
