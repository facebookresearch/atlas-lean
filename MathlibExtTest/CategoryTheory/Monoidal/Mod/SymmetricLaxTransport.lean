/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.SymmetricLaxTransport
public import MathlibExt.AlgebraicTopology.SpectraSource.CategoryTheory.Monoidal.Mod.Comap

/-!
# Unit-scalar checks for lax module transport

A module over the tensor-unit monoid carries its canonical unit action.
Transport along the actual unique monoid map from the source unit, for an
arbitrary lax monoidal functor, recovers the canonical unit action on its
image. This exercises both the actual lax unit and tensorator.
-/

set_option autoImplicit false
noncomputable section
universe uC vC uD vD
open CategoryTheory MonoidalCategory

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
  (G : D ⥤ C) [G.LaxMonoidal]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
example (X : D) :
    ((SymmetricLaxModuleTransport.rightFunctor G
      (default : Mon.trivial C ⟶ (Functor.mapMon G).obj (Mon.trivial D))).obj
        (⟨X⟩ : Mod D (𝟙_ D))).mod.smul = (λ_ (G.obj X)).hom := by
  have hu : (default : Mon.trivial C ⟶ (Functor.mapMon G).obj (Mon.trivial D)).hom =
      Functor.LaxMonoidal.ε G := by
    change Functor.LaxMonoidal.ε G ≫ G.map (𝟙 (𝟙_ D)) = Functor.LaxMonoidal.ε G
    rw [G.map_id, Category.comp_id]
  rw [SymmetricLaxModuleTransport.rightFunctor_action, hu]
  exact (Functor.LaxMonoidal.left_unitality G X).symm

section RestrictionCompositionCompatibility

variable {V : Type uC} [Category.{vC} V] [MonoidalCategory V]
  {W : Type uD} [Category.{vD} W] [MonoidalCategory.MonoidalLeftAction V W]

-- The existing object comparison requires a split composite and fixes a module.
example {A B : V} [MonObj A] [MonObj B]
    (f : A ⟶ B) (g : B ⟶ A) [IsMonHom f] [IsMonHom g]
    (h : g ≫ f = 𝟙 B) (M : Mod W B) :
    M ≅ (Mod.comap g).obj ((Mod.comap f).obj M) :=
  Mod.comapCompIso f g h M

example {A B : V} [MonObj A] [MonObj B]
    (f : A ⟶ B) (g : B ⟶ A) [IsMonHom f] [IsMonHom g]
    (h : g ≫ f = 𝟙 B) (M : Mod W B) :
    (Mod.comapCompIso f g h M).hom.hom = 𝟙 M.X :=
  Mod.comapCompIso_hom_hom f g h M

-- The new functor comparison accepts arbitrary composable monoid morphisms.
example {A B E : V} [MonObj A] [MonObj B] [MonObj E]
    (f : A ⟶ B) (g : B ⟶ E) [IsMonHom f] [IsMonHom g] :
    (Mod.comap (D := W) (f ≫ g) : Mod W E ⥤ Mod W A) ≅
      Mod.comap g ⋙ Mod.comap f :=
  Mod.comapCompNatIso f g

example {A B E : V} [MonObj A] [MonObj B] [MonObj E]
    (f : A ⟶ B) (g : B ⟶ E) [IsMonHom f] [IsMonHom g]
    {M N : Mod W E} (k : M ⟶ N) :
    (Mod.comap (f ≫ g)).map k ≫ (Mod.comapCompNatIso f g).hom.app N =
      (Mod.comapCompNatIso f g).hom.app M ≫ (Mod.comap g ⋙ Mod.comap f).map k :=
  (Mod.comapCompNatIso f g).hom.naturality k

example {A B E : V} [MonObj A] [MonObj B] [MonObj E]
    (f : A ⟶ B) (g : B ⟶ E) [IsMonHom f] [IsMonHom g] (M : Mod W E) :
    ((Mod.comapCompNatIso f g).inv.app M).hom = 𝟙 M.X :=
  Mod.comapCompNatIso_inv_app_hom f g M

example {A B E : V} [AddMonObj A] [AddMonObj B] [AddMonObj E]
    (f : A ⟶ B) (g : B ⟶ E) [IsAddMonHom f] [IsAddMonHom g] :
    (AddMod.comap (D := W) (f ≫ g) : AddMod W E ⥤ AddMod W A) ≅
      AddMod.comap g ⋙ AddMod.comap f :=
  AddMod.comapCompNatIso f g

end RestrictionCompositionCompatibility

end
