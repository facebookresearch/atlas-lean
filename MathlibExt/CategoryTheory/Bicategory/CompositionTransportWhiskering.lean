/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportNaturality

/-!
# Whiskering under an actual change of binary composition

The associator's naturality proves all three compatibility laws for
nested whiskering. The two-cell maps and unit data stay original.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u} [Bicategory.{w,v} B]

private theorem naturalityLeft {D : Type v} [Category.{w} D]
    {A A' R R' : D} (i : A ≅ R) (j : A' ≅ R')
    (η : A ⟶ A') (θ : R ⟶ R') (h : η ≫ j.hom = i.hom ≫ θ) :
    η = i.hom ≫ θ ≫ j.inv := by
  apply (cancel_mono j.hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

private theorem naturalityRight {D : Type v} [Category.{w} D]
    {A A' R R' : D} (i : A ≅ R) (j : A' ≅ R')
    (η : A ⟶ A') (θ : R ⟶ R') (h : η ≫ j.hom = i.hom ≫ θ) :
    θ = i.inv ≫ η ≫ j.hom := by
  apply (cancel_epi i.hom).mp
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h.symm

namespace Obj
variable (d : Data (B := B))

/-- Nested new left whiskering is controlled by the actual transported associator. -/
theorem comp_whiskerLeft {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ e} (η : h ⟶ h') :
    whiskerLeft d (f ≫ g) η = (associator d f g h).hom ≫
      whiskerLeft d f (whiskerLeft d g η) ≫ (associator d f g h').inv := by
  have hn := (associatorNatIso d a b c e).hom.naturality
    (X := ((f,g),h)) (Y := ((f,g),h')) ((𝟙 f,𝟙 g),η)
  dsimp only [Functor.comp_map, Functor.prod_map, Functor.id_map,
    CategoryTheory.prod.associator_map] at hn
  have hi : (d.composition a.value b.value c.value).map (𝟙 f,𝟙 g) =
      𝟙 ((d.composition a.value b.value c.value).obj (f,g)) :=
    (d.composition a.value b.value c.value).map_id (f,g)
  rw [hi] at hn
  change whiskerLeft d (f ≫ g) η ≫
      ((associatorNatIso d a b c e).app ((f,g),h')).hom =
    ((associatorNatIso d a b c e).app ((f,g),h)).hom ≫
      whiskerLeft d f (whiskerLeft d g η) at hn
  rw [associatorNatIso_app, associatorNatIso_app] at hn
  exact naturalityLeft _ _ _ _ hn

/-- Nested new right whiskering is the same original natural associator square. -/
theorem whiskerRight_comp {a b c e : Obj d} {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) (h : c ⟶ e) :
    whiskerRight d η (g ≫ h) = (associator d f g h).inv ≫
      whiskerRight d (whiskerRight d η g) h ≫ (associator d f' g h).hom := by
  have hn := (associatorNatIso d a b c e).hom.naturality
    (X := ((f,g),h)) (Y := ((f',g),h)) ((η,𝟙 g),𝟙 h)
  dsimp only [Functor.comp_map, Functor.prod_map, Functor.id_map,
    CategoryTheory.prod.associator_map] at hn
  have hi : (d.composition b.value c.value e.value).map (𝟙 g,𝟙 h) =
      𝟙 ((d.composition b.value c.value e.value).obj (g,h)) :=
    (d.composition b.value c.value e.value).map_id (g,h)
  rw [hi] at hn
  change whiskerRight d (whiskerRight d η g) h ≫
      ((associatorNatIso d a b c e).app ((f',g),h)).hom =
    ((associatorNatIso d a b c e).app ((f,g),h)).hom ≫
      whiskerRight d η (g ≫ h) at hn
  rw [associatorNatIso_app, associatorNatIso_app] at hn
  exact naturalityRight _ _ _ _ hn

/-- Left followed by right whiskering agrees with the other nesting through the actual associator. -/
theorem whisker_assoc {a b c e : Obj d} (f : a ⟶ b) {g g' : b ⟶ c}
    (η : g ⟶ g') (h : c ⟶ e) :
    whiskerRight d (whiskerLeft d f η) h = (associator d f g h).hom ≫
      whiskerLeft d f (whiskerRight d η h) ≫ (associator d f g' h).inv := by
  have hn := (associatorNatIso d a b c e).hom.naturality
    (X := ((f,g),h)) (Y := ((f,g'),h)) ((𝟙 f,η),𝟙 h)
  change whiskerRight d (whiskerLeft d f η) h ≫
      ((associatorNatIso d a b c e).app ((f,g'),h)).hom =
    ((associatorNatIso d a b c e).app ((f,g),h)).hom ≫
      whiskerLeft d f (whiskerRight d η h) at hn
  rw [associatorNatIso_app, associatorNatIso_app] at hn
  exact naturalityLeft _ _ _ _ hn

end Obj
end CategoryTheory.Bicategory.CompositionTransport
