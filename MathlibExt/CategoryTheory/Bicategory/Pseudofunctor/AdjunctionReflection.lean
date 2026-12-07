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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Reflection of specified bicategorical adjunctions

A pseudofunctor reflects an adjunction between two specified image one-morphisms
when it is full on the two endomorphism categories and faithful on the two
opposite hom categories. The unit and counit are lifted after correcting by
the identity and composition constraints; the existing adjunction-free zigzag
formulas reflect the two triangles.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

variable [(F.toPrelaxFunctor.mapFunctor a a).Full]
  [(F.toPrelaxFunctor.mapFunctor b b).Full]
  [(F.toPrelaxFunctor.mapFunctor a b).Faithful]
  [(F.toPrelaxFunctor.mapFunctor b a).Faithful]

/-- Reflect an adjunction between two specified image one-morphisms.
Only the two endomorphism hom functors must be full and the two opposite hom
functors faithful; no essential-surjectivity hypothesis is required. -/
noncomputable def reflectAdjunction (adj : F.map f ⊣ F.map g) : f ⊣ g := by
  let η : 𝟙 a ⟶ f ≫ g := (F.toPrelaxFunctor.mapFunctor a a).preimage
    ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv)
  let ε : g ≫ f ⟶ 𝟙 b := (F.toPrelaxFunctor.mapFunctor b b).preimage
    ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv)
  have hη : F.map₂ η = (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv :=
    (F.toPrelaxFunctor.mapFunctor a a).map_preimage _
  have hε : F.map₂ ε = (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv :=
    (F.toPrelaxFunctor.mapFunctor b b).map_preimage _
  have hunit : F.mapUnit f g η = adj.unit := by
    simp [mapUnit, hη, Category.assoc]
  have hcounit : F.mapCounit f g ε = adj.counit := by
    simp [mapCounit, hε, Category.assoc]
  exact {
    unit := η
    counit := ε
    left_triangle := by
      apply (F.toPrelaxFunctor.mapFunctor a b).map_injective
      change F.map₂ (leftZigzag η ε) = F.map₂ ((λ_ f).hom ≫ (ρ_ f).inv)
      apply (cancel_epi ((F.mapId a).inv ▷ F.map f ≫
        (F.mapComp (𝟙 a) f).inv)).mp
      apply (cancel_mono ((F.mapComp f (𝟙 b)).hom ≫
        F.map f ◁ (F.mapId b).hom)).mp
      have h := F.map₂_leftZigzag f g η ε
      rw [hunit, hcounit, adj.left_triangle] at h
      simpa [bicategoricalComp, Category.assoc, F.map₂_iso_inv] using h.symm
    right_triangle := by
      apply (F.toPrelaxFunctor.mapFunctor b a).map_injective
      change F.map₂ (rightZigzag η ε) = F.map₂ ((ρ_ g).hom ≫ (λ_ g).inv)
      apply (cancel_epi (F.map g ◁ (F.mapId a).inv ≫
        (F.mapComp g (𝟙 a)).inv)).mp
      apply (cancel_mono ((F.mapComp (𝟙 b) g).hom ≫
        (F.mapId b).hom ▷ F.map g)).mp
      have h := F.map₂_rightZigzag f g η ε
      rw [hunit, hcounit, adj.right_triangle] at h
      simpa [bicategoricalComp, Category.assoc, F.map₂_iso_inv] using h.symm }

/-- The reflected unit is the preimage of the unit corrected by the
identity and composition constraints. -/
lemma reflectAdjunction_unit (adj : F.map f ⊣ F.map g) :
    (F.reflectAdjunction adj).unit =
      (F.toPrelaxFunctor.mapFunctor a a).preimage
        ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv) := rfl

/-- The reflected counit is the preimage of the counit corrected by the
composition and identity constraints. -/
lemma reflectAdjunction_counit (adj : F.map f ⊣ F.map g) :
    (F.reflectAdjunction adj).counit =
      (F.toPrelaxFunctor.mapFunctor b b).preimage
        ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv) := rfl

/-- Mapping the reflected adjunction recovers the specified target adjunction,
including its original unit and counit. -/
@[simp]
theorem mapAdjunction_reflectAdjunction (adj : F.map f ⊣ F.map g) :
    F.mapAdjunction (F.reflectAdjunction adj) = adj := by
  ext
  · change F.mapUnit f g ((F.reflectAdjunction adj).unit) = adj.unit
    rw [reflectAdjunction_unit]
    have h : F.map₂ ((F.toPrelaxFunctor.mapFunctor a a).preimage
        ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv)) =
        (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv :=
      (F.toPrelaxFunctor.mapFunctor a a).map_preimage _
    simp [mapUnit, h, Category.assoc]
  · change F.mapCounit f g ((F.reflectAdjunction adj).counit) = adj.counit
    rw [reflectAdjunction_counit]
    have h : F.map₂ ((F.toPrelaxFunctor.mapFunctor b b).preimage
        ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv)) =
        (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv :=
      (F.toPrelaxFunctor.mapFunctor b b).map_preimage _
    simp [mapCounit, h, Category.assoc]

end CategoryTheory.Pseudofunctor
