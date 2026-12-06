/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.Point.SkyscraperGerms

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
  have h : ((Φ.skyscraperSheafAdjunction.homEquiv F M) f).hom =
      Φ.skyscraperPresheafHomEquiv f :=
    Φ.skyscraperSheafAdjunction_homEquiv_apply_hom f
  exact (congrArg (fun g : F.obj ⟶ Φ.skyscraperPresheaf M ↦
      g.app (op X) ≫ Pi.π (fun (_ : Φ.fiber.obj X) ↦ M) x) h).trans
    (Φ.skyscraperPresheafHomEquiv_app_π f X x)

/-- The actual skyscraper/stalk counit reads the specified coordinate
of a section representing a stalk element. -/
@[reassoc]
theorem toPresheafFiber_skyscraperSheafAdjunction_counit (M : A)
    (X : C) (x : Φ.fiber.obj X) :
    Φ.toPresheafFiber X x (Φ.skyscraperSheaf M).obj ≫
        Φ.skyscraperSheafAdjunction.counit.app M =
      Pi.π (fun (_ : Φ.fiber.obj X) ↦ M) x := by
  have hc : (Φ.skyscraperSheafAdjunction.homEquiv (Φ.skyscraperSheaf M) M).symm
      (𝟙 (Φ.skyscraperSheaf M)) = Φ.skyscraperSheafAdjunction.counit.app M := by
    rw [Adjunction.homEquiv_symm_apply,
      Φ.sheafFiber.map_id (Φ.skyscraperSheaf M), Category.id_comp]
  have h : Φ.skyscraperPresheafHomEquiv.symm (𝟙 (Φ.skyscraperPresheaf M)) =
      Φ.skyscraperSheafAdjunction.counit.app M :=
    (Φ.skyscraperSheafAdjunction_homEquiv_symm_apply
      (𝟙 (Φ.skyscraperSheaf M))).symm.trans hc
  let π : (Φ.skyscraperPresheaf M).obj (op X) ⟶ M :=
    Pi.π (fun (_ : Φ.fiber.obj X) ↦ M) x
  have hπ : (𝟙 ((Φ.skyscraperPresheaf M).obj (op X))) ≫ π = π :=
    Category.id_comp π
  exact (congrArg
      (fun g : Φ.presheafFiber.obj (Φ.skyscraperPresheaf M) ⟶ M ↦
        Φ.toPresheafFiber X x (Φ.skyscraperPresheaf M) ≫ g) h).symm.trans
    ((Φ.toPresheafFiber_skyscraperPresheafHomEquiv_symm
      (𝟙 (Φ.skyscraperPresheaf M)) X x).trans hπ)

end CategoryTheory.GrothendieckTopology.Point
