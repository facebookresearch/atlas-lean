/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceCocycle
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceWord
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# Successive actual replacement comparisons

The self comparison is tested at arbitrary localized objects. The two-change test retains
both projected actions and reads back the entire final Hom word. The final client changes just the cofibrant
choice and then just the fibrant choice. It evaluates the same route on an arbitrary original
arrow against the final literal Q/R word, with no test-only production wrapper.
-/

set_option autoImplicit false

noncomputable section

universe u v uC vC

open CategoryTheory MonoidalCategory Opposite HomotopicalAlgebra
open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality
open EnrichedHomClassesFromAdjunctions ReplacementEnrichedHomMap

namespace MathlibExtTest.EnrichedReplacementChoiceCocycle

section General

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)
local notation "HC" => MorphismProperty.Localization (weakEquivalences C)

variable (d : PointsetData (V := V) (C := C)) (q₁ q₂ q₃ : CofibrantReplacementData (C := C))
  (r₁ r₂ r₃ : FibrantReplacementData (C := C))

local notation "h" => compatibility d

example (X Y : HC) : ((derivedChoiceIso q₁ q₁ r₁ r₁ h).hom.app (op X)).app Y =
    𝟙 (((derived q₁ r₁ h).obj (op X)).obj Y) := by
  rw [derivedChoiceIso_refl]
  rfl

-- Retain both comparisons as distinct steps in the tested route.
private def successiveRoute {X₀ X Y Y₁ : C} (f : X₀ ⟶ X) (g : Y ⟶ Y₁) :
    (γV).obj (X ⟶[V] Y) ⟶ (γV).obj (q₃.Q.obj X₀ ⟶[V] r₃.R.obj Y₁) :=
  ((originalToDerived q₁ r₁ h).app (op X)).app Y ≫
    ((derived q₁ r₁ h).map ((γC).map f).op).app ((γC).obj Y) ≫
    ((derived q₁ r₁ h).obj (op ((γC).obj X₀))).map ((γC).map g) ≫
    ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op ((γC).obj X₀))).app ((γC).obj Y₁) ≫
    ((derivedChoiceIso q₂ q₃ r₂ r₃ h).hom.app (op ((γC).obj X₀))).app ((γC).obj Y₁) ≫
    (valueIso q₃ r₃ h X₀ Y₁).hom

private theorem successiveRoute_word {X₀ X Y Y₁ : C} (f : X₀ ⟶ X) (g : Y ⟶ Y₁) :
    successiveRoute d q₁ q₂ q₃ r₁ r₂ r₃ f g =
      (γV).map (eHomWhiskerRight V (q₃.Q.map f ≫ q₃.q.app X) Y ≫
        eHomWhiskerLeft V (q₃.Q.obj X₀) (r₃.r.app Y ≫ r₃.R.map g)) := by
  let source := (op ((γC).obj X₀))
  let target := (γC).obj Y₁
  let first := ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app source).app target
  let second := ((derivedChoiceIso q₂ q₃ r₂ r₃ h).hom.app source).app target
  let direct := ((derivedChoiceIso q₁ q₃ r₁ r₃ h).hom.app source).app target
  have together : first ≫ second = direct := congrArg (fun i => (i.hom.app source).app target)
    (derivedChoiceIso_trans q₁ q₂ q₃ r₁ r₂ r₃ h)
  change ((originalToDerived q₁ r₁ h).app (op X)).app Y ≫
    ((derived q₁ r₁ h).map ((γC).map f).op).app ((γC).obj Y) ≫
    ((derived q₁ r₁ h).obj source).map ((γC).map g) ≫ first ≫ second ≫
    (valueIso q₃ r₃ h X₀ Y₁).hom = _
  rw [← Category.assoc first second, together]
  exact originalToDerived_choice_twoVariable_word q₁ q₃ r₁ r₃ h f g

private theorem successiveRoute_point {X₀ X Y Y₁ : C} (f : X₀ ⟶ X) (m : X ⟶ Y) (g : Y ⟶ Y₁) :
    (γV).map (eHomEquiv V m) ≫ successiveRoute d q₁ q₂ q₃ r₁ r₂ r₃ f g =
      (γV).map (eHomEquiv V (q₃.Q.map f ≫ (q₃.q.app X ≫ m ≫ r₃.r.app Y) ≫ r₃.R.map g)) := by
  let qAt : q₃.Q.obj X ⟶ X := q₃.q.app X
  let rAt : Y ⟶ r₃.R.obj Y := r₃.r.app Y
  let fullWord := eHomWhiskerRight V (q₃.Q.map f ≫ qAt) Y ≫
    eHomWhiskerLeft V (q₃.Q.obj X₀) (rAt ≫ r₃.R.map g)
  have readback : eHomEquiv V m ≫ fullWord =
      eHomEquiv V (q₃.Q.map f ≫ (qAt ≫ m ≫ rAt) ≫ r₃.R.map g) := by
    dsimp only [fullWord]
    rw [← Category.assoc, element_whiskerRight, element_whiskerLeft]
    simp only [Category.assoc]
  exact (congrArg (fun k => (γV).map (eHomEquiv V m) ≫ k)
    (successiveRoute_word d q₁ q₂ q₃ r₁ r₂ r₃ f g)).trans
    (((γV).map_comp _ _).symm.trans (congrArg (γV).map readback))

-- Change Q and R in separate steps, keeping the original second Q/R functor maps.
example {X₀ X Y Y₁ : C} (f : X₀ ⟶ X) (m : X ⟶ Y) (g : Y ⟶ Y₁) :
    (γV).map (eHomEquiv V m) ≫ successiveRoute d q₁ q₂ q₂ r₁ r₁ r₂ f g =
      (γV).map (eHomEquiv V (q₂.Q.map f ≫ (q₂.q.app X ≫ m ≫ r₂.r.app Y) ≫ r₂.R.map g)) :=
  successiveRoute_point d q₁ q₂ q₂ r₁ r₁ r₂ f m g

end General

#print axioms EnrichedReplacementChoiceNaturality.derivedChoiceIso_refl
#print axioms EnrichedReplacementChoiceNaturality.derivedChoiceIso_trans

end MathlibExtTest.EnrichedReplacementChoiceCocycle
