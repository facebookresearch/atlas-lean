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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.LocallyDiscrete
public import MathlibExt.CategoryTheory.Tricategory.Basic
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# The structural layer of the locally three-discrete tricategory

An arbitrary bicategory can be regarded as a tricategory with only equality 3-cells. A fresh
object carrier is necessary: using the original carrier would conflict with its bicategorical
quiver, whose morphisms are the original 1-cells. For wrapped objects `a` and `b`, the hom is
Mathlib's existing `LocallyDiscrete (a.as ⟶ b.as)`.

This file constructs only `TricategoryStruct`: hom-bicategories, identities, and horizontal
composition. The associator, unitors, modifications, and tricategory axioms belong to later
layers.

Mathlib's `Discrete.Hom` keeps the universe of the wrapped morphism type, so the equality
3-cells live in universe `w`. The original bicategory universes `w`, `v`, and `u` remain
independent; no shrinking or alternative equality-cell carrier is used.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

/-- A fresh object carrier for viewing a bicategory as a tricategory with equality 3-cells. -/
@[ext]
structure LocallyThreeDiscrete (B : Type u) where
  /-- The underlying object of the bicategory. -/
  as : B

namespace LocallyThreeDiscrete

variable {B : Type u}

@[simp]
theorem mk_as (a : LocallyThreeDiscrete B) : mk a.as = a :=
  rfl

/-- `LocallyThreeDiscrete B` has the same objects as `B`. -/
@[simps]
def locallyThreeDiscreteEquiv : LocallyThreeDiscrete B ≃ B where
  toFun := as
  invFun := mk
  left_inv := mk_as
  right_inv _ := rfl

variable (B) [Bicategory.{w, v} B]

/-- The quiver whose 1-cells are wrapped 1-cells of the original bicategory. -/
instance quiver : Quiver.{v} (LocallyThreeDiscrete B) where
  Hom a b := LocallyDiscrete (a.as ⟶ b.as)

variable {B}

/-- The ordinary horizontal-composition bifunctor of the original bicategory. -/
def horizontalCompFunctor (a b c : LocallyThreeDiscrete B) :
    ((a.as ⟶ b.as) × (b.as ⟶ c.as)) ⥤ (a.as ⟶ c.as) :=
  Functor.uncurry.obj (Bicategory.precomposing a.as b.as c.as)

/-- Horizontal composition lifted to locally discrete hom-bicategories. -/
def compPseudofunctor (a b c : LocallyThreeDiscrete B) :
    (LocallyDiscrete (a.as ⟶ b.as) × LocallyDiscrete (b.as ⟶ c.as)) ⥤ᵖ
      LocallyDiscrete (a.as ⟶ c.as) :=
  Functor.toLocallyDiscretePseudofunctor₂
    (C := a.as ⟶ b.as) (D := b.as ⟶ c.as) (E := a.as ⟶ c.as)
    (horizontalCompFunctor a b c)

/-- The structural tricategory data on an arbitrary bicategory, with equality 3-cells. -/
instance tricategoryStruct : TricategoryStruct.{w, w, v, u} (LocallyThreeDiscrete B) where
  homBicategory a b := @locallyDiscreteBicategory.{w, v} (a.as ⟶ b.as)
    (Bicategory.homCategory a.as b.as)
  id' a := .mk (𝟙 a.as)
  comp' := compPseudofunctor _ _ _

/-- The elevated hom-bicategories inherit native local discreteness. -/
instance homLocallyDiscrete (a b : LocallyThreeDiscrete B) :
    Bicategory.IsLocallyDiscrete (a ⟶ b) :=
  inferInstanceAs (Bicategory.IsLocallyDiscrete (LocallyDiscrete (a.as ⟶ b.as)))

/-! ## Definitional projection API -/

/-- A hom in the elevated tricategory is a locally discrete copy of the original hom-category. -/
@[simp]
theorem hom_eq (a b : LocallyThreeDiscrete B) :
    (a ⟶ b) = LocallyDiscrete (a.as ⟶ b.as) :=
  rfl

/-- The elevated identity unwraps to the original bicategorical identity. -/
@[simp]
theorem id_as (a : LocallyThreeDiscrete B) :
    (TricategoryStruct.id' a).as = 𝟙 a.as :=
  rfl

/-- Horizontal composition unwraps to bicategorical composition. -/
@[simp]
theorem comp_obj {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    (TricategoryStruct.comp').obj (f, g) = .mk (f.as ≫ g.as) :=
  rfl

/-- Horizontal composition of 2-cells unwraps to the standard whiskering pasting. -/
@[simp]
theorem comp_map {a b c : LocallyThreeDiscrete B}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    ((TricategoryStruct.comp' (B := LocallyThreeDiscrete B)
      (a := a) (b := b) (c := c)).map
      (X := (f, g)) (Y := (f', g')) (η, θ)).as =
      (η.as ▷ g.as) ≫ (f'.as ◁ θ.as) :=
  rfl

/-- Elevated one-cell composition unwraps to the original composition. -/
@[simp]
theorem comp_as {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).as = f.as ≫ g.as :=
  rfl

/-- Ambient tricategory normalization for native locally-discrete two-cell composition.
This specializes `LocallyDiscrete.comp_as` so generic tricategory hom projections can simplify. -/
@[simp]
theorem twoCell_comp_as {a b : LocallyThreeDiscrete B} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) : (η ≫ θ).as = η.as ≫ θ.as :=
  LocallyDiscrete.comp_as η θ

/-- Ambient tricategory normalization for the native identity two-cell. -/
@[simp]
theorem twoCell_id_as {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    (show Discrete (f.as ⟶ f.as) from 𝟙 f).as = 𝟙 f.as :=
  LocallyDiscrete.id_as f

/-- Elevated right whiskering unwraps to the original right whiskering. -/
theorem whiskerRight₂_as {a b c : LocallyThreeDiscrete B} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) :
    (TricategoryStruct.whiskerRight₂ η h).as = η.as ▷ h.as := by
  change ((TricategoryStruct.comp' (B := LocallyThreeDiscrete B)
    (a := a) (b := b) (c := c)).map
    (X := (f, h)) (Y := (g, h)) (η, 𝟙 h)).as = _
  rw [comp_map]
  simp only [comp_obj]
  change η.as ▷ h.as ≫ g.as ◁ 𝟙 h.as = η.as ▷ h.as
  simp only [whiskerLeft_id, Category.comp_id]

/-- Elevated left whiskering unwraps to the original left whiskering. -/
theorem whiskerLeft₂_as {a b c : LocallyThreeDiscrete B} (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) :
    (TricategoryStruct.whiskerLeft₂ f η).as = f.as ◁ η.as := by
  change ((TricategoryStruct.comp' (B := LocallyThreeDiscrete B)
    (a := a) (b := b) (c := c)).map
    (X := (f, g)) (Y := (f, h)) (𝟙 f, η)).as = _
  rw [comp_map]
  simp only [comp_obj]
  change 𝟙 f.as ▷ g.as ≫ f.as ◁ η.as = f.as ◁ η.as
  simp only [id_whiskerRight, Category.id_comp]

end LocallyThreeDiscrete

end CategoryTheory
