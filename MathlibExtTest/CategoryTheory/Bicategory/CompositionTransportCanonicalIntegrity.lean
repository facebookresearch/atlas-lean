/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportCompleteImport
import Mathlib.CategoryTheory.EqToHom

/-!
The private control functor preserves the original record from
Formal-Math 3745eb266176a8c0d55f788d203a4e8efe4ea450,
MathlibExt/CategoryTheory/Bicategory/CompositionTransport.lean.
Its object map, two-cell map, identity proof and composition proof are unchanged.
The comparison below quantifies over arbitrary objects and two-cells.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace CategoryTheory.Bicategory.CompositionTransport.CanonicalIntegrity
open CategoryTheory CategoryTheory.Bicategory

universe u v w
variable {B : Type u} [Bicategory.{w, v} B]

private def legacyOriginal (a b c : B) : (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) where
  obj f := f.1 ≫ f.2
  map {f g} η := η.1 ▷ f.2 ≫ g.1 ◁ η.2
  map_id f := by simp
  map_comp {f g h} η θ := by
    change (η.1 ≫ θ.1) ▷ f.2 ≫ h.1 ◁ (η.2 ≫ θ.2) =
      (η.1 ▷ f.2 ≫ g.1 ◁ η.2) ≫ (θ.1 ▷ g.2 ≫ h.1 ◁ θ.2)
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    have hx := Bicategory.whisker_exchange θ.1 η.2
    simpa only [Category.assoc] using congrArg
      (fun k => η.1 ▷ f.2 ≫ k ≫ h.1 ◁ θ.2) hx.symm

example (a b c : B) :
    CompositionTransport.original a b c = legacyOriginal a b c := by
  apply Functor.hext (fun X => by
    dsimp only [CompositionTransport.original, horizontalCompFunctor, Functor.uncurry,
      Bicategory.precomposing, Bicategory.precomp, legacyOriginal]
    rfl)
  intro X Y η
  dsimp only [CompositionTransport.original, horizontalCompFunctor, Functor.uncurry,
    Bicategory.precomposing, Bicategory.precomp, legacyOriginal]
  rfl

example (a b c : B) {X Y : (a ⟶ b) × (b ⟶ c)} (η : X ⟶ Y) :
    (CompositionTransport.original a b c).map η =
      η.1 ▷ X.2 ≫ Y.1 ◁ η.2 := by
  dsimp only [CompositionTransport.original]
  exact horizontalCompFunctor_map a b c η.1 η.2

end CategoryTheory.Bicategory.CompositionTransport.CanonicalIntegrity
