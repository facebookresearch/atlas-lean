/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# Whiskering the full composition after lax monoidal base change

The full Hom composition commutes with changes of its two outside endpoints, and
whiskering on one side of its middle variable can be moved to the other side.
The middle identity uses an arbitrary original arrow, not an isomorphism.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uW vW uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory

namespace CategoryTheory.Enriched.ProjectedComposition

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  {W : Type uW} [Category.{vW} W] [MonoidalCategory W]
  {C : Type uC} [Category.{vC} C] [EnrichedOrdinaryCategory V C]
  (P : V ⥤ W) [P.LaxMonoidal]

/-- The full enriched composition after lax monoidal base change. -/
def comp (X Y Z : C) : P.obj (X ⟶[V] Y) ⊗ P.obj (Y ⟶[V] Z) ⟶ P.obj (X ⟶[V] Z) :=
  Functor.LaxMonoidal.μ P _ _ ≫ P.map (eComp V X Y Z)

/-- Projected precomposition on the entire Hom object. -/
abbrev pre {X' X : C} (f : X' ⟶ X) (Y : C) := P.map (eHomWhiskerRight V f Y)

/-- Projected postcomposition on the entire Hom object. -/
abbrev post (X : C) {Y Y' : C} (g : Y ⟶ Y') := P.map (eHomWhiskerLeft V X g)

omit [MonoidalCategory W] [P.LaxMonoidal] in
theorem post_comp (X : C) {Y Y' Y'' : C} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    post P X f ≫ post P X g = post P X (f ≫ g) := by
  rw [post, post, post, ← P.map_comp, eHomWhiskerLeft_comp]

omit [MonoidalCategory W] [P.LaxMonoidal] in
theorem exchange {X' X Y Y' : C} (f : X' ⟶ X) (g : Y ⟶ Y') :
    post P X g ≫ pre P f Y' = pre P f Y ≫ post P X' g := by
  simp only [pre, post, ← P.map_comp, eHom_whisker_exchange]

variable {P}

/-- The full composition commutes with simultaneous pre- and postcomposition. -/
theorem outer {X' X Y Z Z' : C} (f : X' ⟶ X) (g : Z ⟶ Z') :
    comp P X Y Z ≫ pre P f Z ≫ post P X' g =
      (pre P f Y ⊗ₘ post P Y g) ≫ comp P X' Y Z' := by
  have pointset : eComp V X Y Z ≫ eHomWhiskerRight V f Z ≫ eHomWhiskerLeft V X' g =
      (eHomWhiskerRight V f Y ⊗ₘ eHomWhiskerLeft V Y g) ≫ eComp V X' Y Z' := by
    rw [eComp_eHomWhiskerRight_assoc, eComp_eHomWhiskerLeft, tensorHom_def_assoc]
  unfold comp pre post
  rw [Functor.LaxMonoidal.μ_natural_assoc]
  simp only [Category.assoc, ← P.map_comp, pointset]

/-- An arbitrary original middle arrow can act on either input of the full composition. -/
theorem middle {X Y Y' Z : C} (f : Y ⟶ Y') :
    (post P X f ⊗ₘ 𝟙 (P.obj (Y' ⟶[V] Z))) ≫ comp P X Y' Z =
      (𝟙 (P.obj (X ⟶[V] Y)) ⊗ₘ pre P f Z) ≫ comp P X Y Z := by
  have pointset : (eHomWhiskerLeft V X f ⊗ₘ 𝟙 (Y' ⟶[V] Z)) ≫ eComp V X Y' Z =
      (𝟙 (X ⟶[V] Y) ⊗ₘ eHomWhiskerRight V f Z) ≫ eComp V X Y Z := by
    rw [tensorHom_id, id_tensorHom]
    dsimp only [eHomWhiskerLeft, eHomWhiskerRight]
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← e_assoc',
      associator_naturality_middle_assoc, triangle_assoc_comp_right_inv_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  unfold comp pre post
  rw [← P.map_id, ← P.map_id, Functor.LaxMonoidal.μ_natural_assoc,
    Functor.LaxMonoidal.μ_natural_assoc, ← P.map_comp, ← P.map_comp, pointset]

/-- The middle balance retains arbitrary generalized elements on both sides. -/
theorem middle_inputs {X Y Y' Z : C} (f : Y ⟶ Y') {A B : W}
    (a : A ⟶ P.obj (X ⟶[V] Y)) (b : B ⟶ P.obj (Y' ⟶[V] Z)) :
    ((a ≫ post P X f) ⊗ₘ b) ≫ comp P X Y' Z =
      (a ⊗ₘ (b ≫ pre P f Z)) ≫ comp P X Y Z := by
  simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id] using
    congrArg (fun k => (a ⊗ₘ b) ≫ k) (middle (P := P) (X := X) (Z := Z) f)

/-- Outside whiskering acts on both arbitrary generalized inputs. -/
theorem outer_inputs {X' X Y Z Z' : C} (f : X' ⟶ X) (g : Z ⟶ Z') {A B : W}
    (a : A ⟶ P.obj (X ⟶[V] Y)) (b : B ⟶ P.obj (Y ⟶[V] Z)) :
    (a ⊗ₘ b) ≫ comp P X Y Z ≫ pre P f Z ≫ post P X' g =
      ((a ≫ pre P f Y) ⊗ₘ (b ≫ post P Y g)) ≫ comp P X' Y Z' := by
  simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc] using
    congrArg (fun k => (a ⊗ₘ b) ≫ k) (outer (P := P) (Y := Y) f g)

end CategoryTheory.Enriched.ProjectedComposition
