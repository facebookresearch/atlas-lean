/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Units and counits of the geometric-stalk adjunction

The coordinates of the unit into a skyscraper sheaf are the canonical
maps into the stalk colimit. The counit reads the coordinate indexed by
the chosen point of a neighborhood. These formulas use the native
stalk/skyscraper hom-equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uA vA w

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) {A : Type uA} [Category.{vA} A]
  [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]

/-- Transposing a map from the stalk gives its value on each raw section
representative as a coordinate of the skyscraper sheaf. -/
@[reassoc]
theorem skyscraperSheafAdjunction_homEquiv_app_π {F : Sheaf J A} {M : A}
    (f : Φ.sheafFiber.obj F ⟶ M) (X : C) (x : Φ.fiber.obj X) :
    ((Φ.skyscraperSheafAdjunction.homEquiv F M) f).hom.app (op X) ≫
        Pi.π (fun (_ : Φ.fiber.obj X) ↦ M) x =
      Φ.toPresheafFiber X x F.obj ≫ f := by
  rw [Φ.skyscraperSheafAdjunction_homEquiv_apply_hom f]
  exact Φ.skyscraperPresheafHomEquiv_app_π f X x

/-- Each coordinate of the actual stalk/skyscraper unit is the canonical
map from sections on that neighborhood into the stalk. -/
@[reassoc]
theorem skyscraperSheafAdjunction_unit_app_π (F : Sheaf J A)
    (X : C) (x : Φ.fiber.obj X) :
    (Φ.skyscraperSheafAdjunction.unit.app F).hom.app (op X) ≫
        Pi.π (fun (_ : Φ.fiber.obj X) ↦ Φ.sheafFiber.obj F) x =
      Φ.toPresheafFiber X x F.obj := by
  have h := Φ.skyscraperSheafAdjunction_homEquiv_app_π
    (𝟙 (Φ.sheafFiber.obj F)) X x
  have hu : Φ.skyscraperSheafAdjunction.homEquiv F
      (Φ.sheafFiber.obj F) (𝟙 (Φ.sheafFiber.obj F)) =
      Φ.skyscraperSheafAdjunction.unit.app F := by
    rw [Adjunction.homEquiv_apply,
      Φ.skyscraperSheafFunctor.map_id (Φ.sheafFiber.obj F), Category.comp_id]
  simpa only [hu, Category.comp_id] using h

/-- The actual skyscraper/stalk counit reads the specified coordinate
of a section representing a stalk element. -/
@[reassoc]
theorem toPresheafFiber_skyscraperSheafAdjunction_counit (M : A)
    (X : C) (x : Φ.fiber.obj X) :
    Φ.toPresheafFiber X x (Φ.skyscraperSheaf M).obj ≫
        Φ.skyscraperSheafAdjunction.counit.app M =
      Pi.π (fun (_ : Φ.fiber.obj X) ↦ M) x := by
  have h := Φ.skyscraperSheafAdjunction_homEquiv_symm_apply
    (𝟙 (Φ.skyscraperSheaf M))
  have hc : (Φ.skyscraperSheafAdjunction.homEquiv (Φ.skyscraperSheaf M) M).symm
      (𝟙 (Φ.skyscraperSheaf M)) = Φ.skyscraperSheafAdjunction.counit.app M := by
    rw [Adjunction.homEquiv_symm_apply,
      Φ.sheafFiber.map_id (Φ.skyscraperSheaf M), Category.id_comp]
  rw [hc] at h
  rw [h]
  simpa only [NatTrans.id_app, Category.id_comp] using
    Φ.toPresheafFiber_skyscraperPresheafHomEquiv_symm
      (𝟙 (Φ.skyscraperPresheaf M)) X x

end CategoryTheory.GrothendieckTopology.Point
