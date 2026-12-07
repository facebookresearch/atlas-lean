/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Generic pseudofunctor end-map monoidal bridge

For a pseudofunctor `P : B ⥤ᵖ C` and an object `a : B`, the hom-functor
`P.toPrelaxFunctor.mapFunctor a a : (a ⟶ a) ⥤ (P.obj a ⟶ P.obj a)`
between the canonical bicategorical endomorphism monoidal categories
(`Mathlib.CategoryTheory.Bicategory.End`, tensor given by `≫`) is monoidal.

The unit isomorphism is the inverse orientation `(P.mapId a).symm` and the
tensor isomorphism is the inverse orientation `(P.mapComp _ _).symm`
(lax orientation). All `Functor.CoreMonoidal` laws are proved from the pinned
pseudofunctor/oplax laws via `Functor.CoreMonoidal.mk'`; no placeholders,
axioms, or broad automation is used.

## Main definitions

* `Pseudofunctor.endMapCoreMonoidal` — the `Functor.CoreMonoidal` structure.
* `Pseudofunctor.endMapMonoidal` — the induced `Functor.Monoidal` instance.
* `Pseudofunctor.endMapCoreMonoidal_εIso_hom`,
  `Pseudofunctor.endMapCoreMonoidal_μIso_hom` — unit/tensor hom projections.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open Category

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable (P : B ⥤ᵖ C) (a : B)

/-- Generic bridge: the endomorphism hom-functor of a pseudofunctor is
core-monoidal with inverse-orientation constraints. -/
def endMapCoreMonoidal :
    (P.toPrelaxFunctor.mapFunctor a a).CoreMonoidal :=
  Functor.CoreMonoidal.mk'
    (εIso := (P.mapId a).symm)
    (μIso := fun X Y => (P.mapComp X Y).symm)
    (μIso_inv_natural_left := fun {X Y} f X' => by
      change (P.mapComp X X').hom ≫ P.map₂ f ▷ P.map X' =
        P.map₂ (f ▷ X') ≫ (P.mapComp Y X').hom
      exact (P.toOplax.mapComp_naturality_left f X').symm)
    (μIso_inv_natural_right := fun {X Y} X' f => by
      change (P.mapComp X' X).hom ≫ P.map X' ◁ P.map₂ f =
        P.map₂ (X' ◁ f) ≫ (P.mapComp X' Y).hom
      exact (P.toOplax.mapComp_naturality_right X' f).symm)
    (oplax_associativity := fun X Y Z => by
      change (P.mapComp (X ≫ Y) Z).hom ≫ (P.mapComp X Y).hom ▷ P.map Z ≫
          (Bicategory.associator (P.map X) (P.map Y) (P.map Z)).hom =
        P.map₂ (Bicategory.associator X Y Z).hom ≫ (P.mapComp X (Y ≫ Z)).hom ≫
          P.map X ◁ (P.mapComp Y Z).hom
      exact (P.toOplax.map₂_associator X Y Z).symm)
    (oplax_left_unitality := fun X => by
      change (Bicategory.leftUnitor (P.map X)).inv =
        P.map₂ (Bicategory.leftUnitor X).inv ≫ (P.mapComp (𝟙 a) X).hom ≫
          (P.mapId a).hom ▷ P.map X
      have hcomp := P.toOplax.mapComp_id_left (f := X)
      change (P.mapComp (𝟙 a) X).hom ≫ (P.mapId a).hom ▷ P.map X =
        P.map₂ (Bicategory.leftUnitor X).hom ≫
          (Bicategory.leftUnitor (P.map X)).inv at hcomp
      have hcancel : P.map₂ (Bicategory.leftUnitor X).inv ≫
          P.map₂ (Bicategory.leftUnitor X).hom = 𝟙 (P.map X) := by
        rw [← P.toPrelaxFunctor.map₂_comp, Iso.inv_hom_id,
          P.toPrelaxFunctor.map₂_id]
      calc (Bicategory.leftUnitor (P.map X)).inv
          = 𝟙 (P.map X) ≫ (Bicategory.leftUnitor (P.map X)).inv := by
            rw [Category.id_comp]
        _ = (P.map₂ (Bicategory.leftUnitor X).inv ≫
              P.map₂ (Bicategory.leftUnitor X).hom) ≫
            (Bicategory.leftUnitor (P.map X)).inv := by
            rw [hcancel]
        _ = P.map₂ (Bicategory.leftUnitor X).inv ≫
              (P.map₂ (Bicategory.leftUnitor X).hom ≫
                (Bicategory.leftUnitor (P.map X)).inv) := by
            rw [Category.assoc]
        _ = P.map₂ (Bicategory.leftUnitor X).inv ≫
              ((P.mapComp (𝟙 a) X).hom ≫
                (P.mapId a).hom ▷ P.map X) := by
            rw [← hcomp]
        _ = P.map₂ (Bicategory.leftUnitor X).inv ≫
              (P.mapComp (𝟙 a) X).hom ≫
              (P.mapId a).hom ▷ P.map X :=
            rfl)
    (oplax_right_unitality := fun X => by
      change (Bicategory.rightUnitor (P.map X)).inv =
        P.map₂ (Bicategory.rightUnitor X).inv ≫ (P.mapComp X (𝟙 a)).hom ≫
          P.map X ◁ (P.mapId a).hom
      have hcomp := P.toOplax.mapComp_id_right (f := X)
      change (P.mapComp X (𝟙 a)).hom ≫ P.map X ◁ (P.mapId a).hom =
        P.map₂ (Bicategory.rightUnitor X).hom ≫
          (Bicategory.rightUnitor (P.map X)).inv at hcomp
      have hcancel : P.map₂ (Bicategory.rightUnitor X).inv ≫
          P.map₂ (Bicategory.rightUnitor X).hom = 𝟙 (P.map X) := by
        rw [← P.toPrelaxFunctor.map₂_comp, Iso.inv_hom_id,
          P.toPrelaxFunctor.map₂_id]
      calc (Bicategory.rightUnitor (P.map X)).inv
          = 𝟙 (P.map X) ≫ (Bicategory.rightUnitor (P.map X)).inv := by
            rw [Category.id_comp]
        _ = (P.map₂ (Bicategory.rightUnitor X).inv ≫
              P.map₂ (Bicategory.rightUnitor X).hom) ≫
            (Bicategory.rightUnitor (P.map X)).inv := by
            rw [hcancel]
        _ = P.map₂ (Bicategory.rightUnitor X).inv ≫
              (P.map₂ (Bicategory.rightUnitor X).hom ≫
                (Bicategory.rightUnitor (P.map X)).inv) := by
            rw [Category.assoc]
        _ = P.map₂ (Bicategory.rightUnitor X).inv ≫
              ((P.mapComp X (𝟙 a)).hom ≫
                P.map X ◁ (P.mapId a).hom) := by
            rw [← hcomp]
        _ = P.map₂ (Bicategory.rightUnitor X).inv ≫
              (P.mapComp X (𝟙 a)).hom ≫
              P.map X ◁ (P.mapId a).hom :=
            rfl)

/-- Induced monoidal structure on the endomorphism hom-functor. -/
instance endMapMonoidal :
    (P.toPrelaxFunctor.mapFunctor a a).Monoidal :=
  (endMapCoreMonoidal P a).toMonoidal

/-- Unit hom projection for the bridge. -/
@[simp]
theorem endMapCoreMonoidal_εIso_hom :
    (endMapCoreMonoidal P a).εIso.hom = (P.mapId a).inv :=
  rfl

/-- Tensor hom projection for the bridge. -/
@[simp]
theorem endMapCoreMonoidal_μIso_hom (X Y : a ⟶ a) :
    ((endMapCoreMonoidal P a).μIso X Y).hom = (P.mapComp X Y).inv :=
  rfl

end Pseudofunctor

end CategoryTheory
