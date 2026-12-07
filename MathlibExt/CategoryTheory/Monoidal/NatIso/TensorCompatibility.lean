/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Tensor compatibility of natural isomorphisms

The tensor equation for the specified monoidal functors is preserved by
inversion, composition, and whiskering. This property does not add a unit
equation or replace either functor's existing monoidal structure.
-/

@[expose] public section

namespace CategoryTheory.NatIso

open MonoidalCategory

universe uA₁ vA₁ uA₂ vA₂ uA₃ vA₃

variable {A : Type uA₁} [Category.{vA₁} A] [MonoidalCategory A]
  {B : Type uA₂} [Category.{vA₂} B] [MonoidalCategory B]
  {C : Type uA₃} [Category.{vA₃} C] [MonoidalCategory C]

/-- Tensor compatibility, stated with the existing monoidal structures. -/
def IsTensorCompatible {F G : A ⥤ B} [F.Monoidal] [G.Monoidal]
    (i : F ≅ G) : Prop :=
  ∀ X Y : A, Functor.LaxMonoidal.μ F X Y ≫ (i.app (X ⊗ Y)).hom =
    (tensorIso (i.app X) (i.app Y)).hom ≫ Functor.LaxMonoidal.μ G X Y

theorem IsTensorCompatible.symm
    {F G : A ⥤ B} [F.Monoidal] [G.Monoidal]
    (i : F ≅ G) (hi : IsTensorCompatible i) :
    IsTensorCompatible i.symm := by
  intro X Y
  change Functor.LaxMonoidal.μ G X Y ≫ (i.app (X ⊗ Y)).inv =
    ((i.app X).inv ⊗ₘ (i.app Y).inv) ≫ Functor.LaxMonoidal.μ F X Y
  apply (cancel_mono (i.app (X ⊗ Y)).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hi X Y]
  simp only [tensorIso_hom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

theorem IsTensorCompatible.trans
    {F G H : A ⥤ B} [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (i : F ≅ G) (j : G ≅ H)
    (hi : IsTensorCompatible i) (hj : IsTensorCompatible j) :
    IsTensorCompatible (i ≪≫ j) := by
  intro X Y
  change Functor.LaxMonoidal.μ F X Y ≫
      ((i.app (X ⊗ Y)).hom ≫ (j.app (X ⊗ Y)).hom) =
    (((i.app X).hom ≫ (j.app X).hom) ⊗ₘ
      ((i.app Y).hom ≫ (j.app Y).hom)) ≫ Functor.LaxMonoidal.μ H X Y
  calc
    _ = (Functor.LaxMonoidal.μ F X Y ≫ (i.app (X ⊗ Y)).hom) ≫
        (j.app (X ⊗ Y)).hom := by simp only [Category.assoc]
    _ = ((tensorIso (i.app X) (i.app Y)).hom ≫
        Functor.LaxMonoidal.μ G X Y) ≫ (j.app (X ⊗ Y)).hom := by rw [hi X Y]
    _ = (tensorIso (i.app X) (i.app Y)).hom ≫
        ((tensorIso (j.app X) (j.app Y)).hom ≫
          Functor.LaxMonoidal.μ H X Y) := by rw [Category.assoc, hj X Y]
    _ = _ := by
      simp only [tensorIso_hom, ← Category.assoc,
        MonoidalCategory.tensorHom_comp_tensorHom]

theorem IsTensorCompatible.whiskerRight
    {F G : A ⥤ B} [F.Monoidal] [G.Monoidal]
    (i : F ≅ G) (hi : IsTensorCompatible i)
    (J : B ⥤ C) [J.Monoidal] :
    IsTensorCompatible (Functor.isoWhiskerRight i J) := by
  intro X Y
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc]
  have hn := Functor.LaxMonoidal.μ_natural J (i.app X).hom (i.app Y).hom
  change Functor.LaxMonoidal.μ J (F.obj X) (F.obj Y) ≫
      J.map (Functor.LaxMonoidal.μ F X Y) ≫ J.map (i.app (X ⊗ Y)).hom =
    (J.map (i.app X).hom ⊗ₘ J.map (i.app Y).hom) ≫
      Functor.LaxMonoidal.μ J (G.obj X) (G.obj Y) ≫
      J.map (Functor.LaxMonoidal.μ G X Y)
  calc
    _ = Functor.LaxMonoidal.μ J (F.obj X) (F.obj Y) ≫
        J.map (Functor.LaxMonoidal.μ F X Y ≫ (i.app (X ⊗ Y)).hom) := by
      rw [J.map_comp]
    _ = Functor.LaxMonoidal.μ J (F.obj X) (F.obj Y) ≫
        J.map ((tensorIso (i.app X) (i.app Y)).hom ≫
          Functor.LaxMonoidal.μ G X Y) := by rw [hi X Y]
    _ = (Functor.LaxMonoidal.μ J (F.obj X) (F.obj Y) ≫
        J.map ((i.app X).hom ⊗ₘ (i.app Y).hom)) ≫
        J.map (Functor.LaxMonoidal.μ G X Y) := by
      simp only [J.map_comp, tensorIso_hom, Category.assoc]
    _ = ((J.map (i.app X).hom ⊗ₘ J.map (i.app Y).hom) ≫
        Functor.LaxMonoidal.μ J (G.obj X) (G.obj Y)) ≫
        J.map (Functor.LaxMonoidal.μ G X Y) := by rw [← hn]
    _ = _ := by simp only [Category.assoc]

theorem IsTensorCompatible.whiskerLeft
    {F G : B ⥤ C} [F.Monoidal] [G.Monoidal]
    (L : A ⥤ B) [L.Monoidal]
    (i : F ≅ G) (hi : IsTensorCompatible i) :
    IsTensorCompatible (Functor.isoWhiskerLeft L i) := by
  intro X Y
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc]
  have hn : F.map (Functor.LaxMonoidal.μ L X Y) ≫
      (i.app (L.obj (X ⊗ Y))).hom =
    (i.app (L.obj X ⊗ L.obj Y)).hom ≫ G.map (Functor.LaxMonoidal.μ L X Y) :=
    i.hom.naturality (Functor.LaxMonoidal.μ L X Y)
  change Functor.LaxMonoidal.μ F (L.obj X) (L.obj Y) ≫
      F.map (Functor.LaxMonoidal.μ L X Y) ≫ (i.app (L.obj (X ⊗ Y))).hom =
    ((i.app (L.obj X)).hom ⊗ₘ (i.app (L.obj Y)).hom) ≫
      Functor.LaxMonoidal.μ G (L.obj X) (L.obj Y) ≫
      G.map (Functor.LaxMonoidal.μ L X Y)
  calc
    _ = Functor.LaxMonoidal.μ F (L.obj X) (L.obj Y) ≫
        ((i.app (L.obj X ⊗ L.obj Y)).hom ≫ G.map (Functor.LaxMonoidal.μ L X Y)) := by
      rw [hn]
    _ = (Functor.LaxMonoidal.μ F (L.obj X) (L.obj Y) ≫
        (i.app (L.obj X ⊗ L.obj Y)).hom) ≫ G.map (Functor.LaxMonoidal.μ L X Y) := by
      simp only [Category.assoc]
    _ = _ := by
      rw [hi (L.obj X) (L.obj Y)]
      simp only [tensorIso_hom, Category.assoc]

theorem IsTensorCompatible.associator
    (F : A ⥤ B) [F.Monoidal] (G : B ⥤ C) [G.Monoidal]
    {D : Type*} [Category D] [MonoidalCategory D]
    (H : C ⥤ D) [H.Monoidal] :
    IsTensorCompatible (Functor.associator F G H) := by
  intro X Y
  exact NatTrans.IsMonoidal.tensor (τ := (Functor.associator F G H).hom) X Y

end CategoryTheory.NatIso
