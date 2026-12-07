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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Comparison
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Associativity of native cubical rectangles

The primitive axis images and their composite images are separate parameters.
The two interchanger additivity equations and the mapped source associator
supply the original three-arrow comparison diagram.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w v u

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]

/-- The entire cubical associativity diagram, retaining all axis transports. -/
theorem rectangleComparison_associativity
    {x₀ x₁ x₂ x₃ y₁ y₂ y₃ z₂ z₃ t₃ : D}
    {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃}
    {d : x₁ ⟶ y₁} {e : x₂ ⟶ y₂} {f : x₃ ⟶ y₃}
    {g : y₁ ⟶ y₂} {h : y₂ ⟶ y₃}
    {i : y₂ ⟶ z₂} {j : y₃ ⟶ z₃} {k : z₂ ⟶ z₃} {l : z₃ ⟶ t₃}
    {ab : x₀ ⟶ x₂} {ei : x₂ ⟶ z₂} {fj : x₃ ⟶ z₃}
    {bc : x₁ ⟶ x₃} {gh : y₁ ⟶ y₃} {jl : y₃ ⟶ t₃}
    {abcLeft abcRight : x₀ ⟶ x₃} {fjlLeft fjlRight : x₃ ⟶ t₃}
    (hab : ab = a ≫ b) (hei : ei = e ≫ i) (hfj : fj = f ≫ j)
    (hbc : bc = b ≫ c) (hgh : gh = g ≫ h) (hjl : jl = j ≫ l)
    (hLeft₁ : abcLeft = ab ≫ c) (hLeft₂ : fjlLeft = fj ≫ l)
    (hRight₁ : abcRight = a ≫ bc) (hRight₂ : fjlRight = f ≫ jl)
    (p : b ≫ e ≅ d ≫ g) (q : c ≫ f ≅ e ≫ h) (r : h ≫ j ≅ i ≫ k)
    (γL : c ≫ fj ≅ ei ≫ k) (γR : bc ≫ f ≅ d ≫ gh)
    (hL : γL =
      eqToIso (congrArg (fun m => c ≫ m) hfj) ≪≫ (α_ c f j).symm ≪≫
        whiskerRightIso q j ≪≫ α_ e h j ≪≫ whiskerLeftIso e r ≪≫
          (α_ e i k).symm ≪≫ (eqToIso (congrArg (fun m => m ≫ k) hei)).symm)
    (hR : γR =
      eqToIso (congrArg (fun m => m ≫ f) hbc) ≪≫ α_ b c f ≪≫
        whiskerLeftIso b q ≪≫ (α_ b e h).symm ≪≫ whiskerRightIso p h ≪≫
          α_ d g h ≪≫ (eqToIso (congrArg (fun m => d ≫ m) hgh)).symm)
    (hSource : abcLeft ≫ fjlLeft = abcRight ≫ fjlRight) :
    (rectangleComparison ab c fj ei k l abcLeft fjlLeft hLeft₁ hLeft₂ γL).hom ≫
        (rectangleComparison a b e d g i ab ei hab hei p).hom ▷ (k ≫ l) ≫
          (α_ (a ≫ d) (g ≫ i) (k ≫ l)).hom =
      eqToHom hSource ≫
        (rectangleComparison a bc f d gh jl abcRight fjlRight hRight₁ hRight₂ γR).hom ≫
          (a ≫ d) ◁ (rectangleComparison g h j i k l gh jl hgh hjl r).hom := by
  subst γL
  subst γR
  subst ab
  subst ei
  subst fj
  subst bc
  subst gh
  subst jl
  subst abcLeft
  subst fjlLeft
  subst abcRight
  subst fjlRight
  have hSource' : eqToHom hSource =
      (whiskerRightIso (α_ a b c) ((f ≫ j) ≫ l) ≪≫
        whiskerLeftIso (a ≫ b ≫ c) (α_ f j l)).hom := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom,
      Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]
  rw [hSource']
  dsimp only [rectangleComparison]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    eqToHom_refl, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id,
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  bicat_normalize [Bicategory.whisker_exchange]

end CategoryTheory.Gray.CubicalData
