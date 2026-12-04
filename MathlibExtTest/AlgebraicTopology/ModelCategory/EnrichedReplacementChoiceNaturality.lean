/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceNaturality
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions
import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementEnrichedHomWord

/-!
# Localized choice comparison for actual enriched-functor Hom words

The ordinary input is an arbitrary unit-graded enriched-functor transformation. Its two
replacement representatives are computed separately as literal words and then projected.
A genuine full Hom enrichment on the functor category is an input to this client; the
ordinary unit-graded category alone does not supply it.
-/

set_option autoImplicit false

noncomputable section

universe u v uA uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite HomotopicalAlgebra
open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality
open EnrichedHomClassesFromAdjunctions ReplacementEnrichedHomWord ReplacementEnrichedHomMap

namespace MathlibExtTest.EnrichedReplacementChoiceNaturality

section General

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (d : PointsetData (V := V) (C := C)) (q₁ q₂ : CofibrantReplacementData (C := C))
  (r : FibrantReplacementData (C := C))

local notation "h" => compatibility d

private def localizedWord (q : CofibrantReplacementData (C := C)) {X Y : C} (m : X ⟶ Y) :
    (γV).obj (𝟙_ V) ⟶ ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) :=
  (γV).map (eHomEquiv V ((q.q.app X ≫ m ≫ r.r.app Y))) ≫ (valueIso q r h X Y).inv

private theorem localizedWord_eq (q : CofibrantReplacementData (C := C)) {X Y : C}
    (m : X ⟶ Y) :
    (γV).map (eHomEquiv V m) ≫ ((originalToDerived q r h).app (op X)).app Y =
      localizedWord d r q m := by
  let input := (γV).map (eHomEquiv V m)
  let changeMap := (γV).map (homMap (V := V) q.q r.r X Y)
  let coord := (valueIso q r h X Y).inv
  change input ≫ (changeMap ≫ coord) = (γV).map (eHomEquiv V ((q.q.app X ≫ m ≫ r.r.app Y))) ≫ coord
  refine (Category.assoc input changeMap coord).symm.trans (congrArg (fun k => k ≫ coord) ?_)
  exact ((γV).map_comp _ _).symm.trans (congrArg (γV).map (homMap_element q.q r.r m))

private theorem word_comparison {X Y : C} (m : X ⟶ Y) :
    localizedWord d r q₁ m ≫
        ((derivedChoiceIso q₁ q₂ r r h).hom.app (op ((γC).obj X))).app ((γC).obj Y) =
      localizedWord d r q₂ m := by
  let input := (γV).map (eHomEquiv V m)
  let changeMap := ((originalToDerived q₁ r h).app (op X)).app Y
  let comparisonMap :=
    ((derivedChoiceIso q₁ q₂ r r h).hom.app (op ((γC).obj X))).app ((γC).obj Y)
  have hsquare := congrArg (fun t => (t.app (op X)).app Y)
    (originalToDerived_choice q₁ q₂ r r h)
  change changeMap ≫ comparisonMap = ((originalToDerived q₂ r h).app (op X)).app Y at hsquare
  calc
    _ = (input ≫ changeMap) ≫ comparisonMap :=
      congrArg (fun k => k ≫ comparisonMap) (localizedWord_eq d r q₁ m).symm
    _ = input ≫ (changeMap ≫ comparisonMap) := Category.assoc _ _ _
    _ = _ := (congrArg (fun k => input ≫ k) hsquare).trans (localizedWord_eq d r q₂ m)

private theorem localizedWord_source (q : CofibrantReplacementData (C := C)) {X₀ X Y : C}
    (f : X₀ ⟶ X) (m : X ⟶ Y) :
    localizedWord d r q m ≫
        ((derived q r h).map ((γC).map f).op).app ((γC).obj Y) =
      localizedWord d r q (f ≫ m) := by
  let input := (γV).map (eHomEquiv V m)
  let pre := (γV).map (eHomWhiskerRight V f Y)
  let N := originalToDerived q r h
  let before : (γV).obj (X ⟶[V] Y) ⟶
      ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) := (N.app (op X)).app Y
  let after : (γV).obj (X₀ ⟶[V] Y) ⟶
      ((derived q r h).obj (op ((γC).obj X₀))).obj ((γC).obj Y) := (N.app (op X₀)).app Y
  let action := ((derived q r h).map ((γC).map f).op).app ((γC).obj Y)
  have natural : pre ≫ after = before ≫ action :=
    congrArg (fun t => t.app Y) (N.naturality f.op)
  have inputWord : input ≫ pre = (γV).map (eHomEquiv V (f ≫ m)) :=
    ((γV).map_comp _ _).symm.trans (congrArg (γV).map (element_whiskerRight f m))
  calc
    _ = (input ≫ before) ≫ action :=
      congrArg (fun k => k ≫ action) (localizedWord_eq d r q m).symm
    _ = input ≫ (before ≫ action) := Category.assoc _ _ _
    _ = input ≫ (pre ≫ after) := congrArg (fun k => input ≫ k) natural.symm
    _ = (input ≫ pre) ≫ after := (Category.assoc _ _ _).symm
    _ = _ := (congrArg (fun k => k ≫ after) inputWord).trans
      (localizedWord_eq d r q (f ≫ m))

-- Changing the counit by an actual automorphism changes the record when a component differs.
private def twist (a : q₁.Q ≅ q₁.Q) : CofibrantReplacementData (C := C) where
  Q := q₁.Q
  q := a.hom ≫ q₁.q
  q_cofibrant := q₁.q_cofibrant
  q_trivialFibration X := by
    change trivialFibrations C (a.hom.app X ≫ q₁.q.app X)
    exact (trivialFibrations C).comp_mem _ _ (mem_trivialFibrations (a.hom.app X))
      (q₁.q_trivialFibration X)

-- A changed counit and arbitrary original morphism, not the identity point from the earlier test.
example (a : q₁.Q ≅ q₁.Q) {X Y : C} (m : X ⟶ Y)
    (different : a.hom.app X ≫ q₁.q.app X ≠ q₁.q.app X) :
    twist q₁ a ≠ q₁ ∧
      localizedWord d r q₁ m ≫
        ((derivedChoiceIso q₁ (twist q₁ a) r r h).hom.app (op ((γC).obj X))).app ((γC).obj Y) =
      (γV).map (eHomEquiv V (a.hom.app X ≫ q₁.q.app X ≫ m ≫ r.r.app Y)) ≫
        (valueIso (twist q₁ a) r h X Y).inv := by
  refine ⟨?_, (word_comparison d q₁ (twist q₁ a) r m).trans ?_⟩
  · intro he
    have sameCounit : ∀ (left right : CofibrantReplacementData (C := C)),
        left = right → HEq left.q right.q := by
      intro left right eq
      subst right
      rfl
    exact different (congrArg (fun t : q₁.Q ⟶ 𝟭 C => t.app X)
      (eq_of_heq (sameCounit (twist q₁ a) q₁ he)))
  · change (γV).map (eHomEquiv V ((a.hom.app X ≫ q₁.q.app X) ≫ m ≫ r.r.app Y)) ≫ _ = _
    rw [Category.assoc]

end General

section EnrichedFunctorWords

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] [ModelCategory V] {A : Type uA} [EnrichedCategory V A]
  [ModelCategory (EnrichedFunctorCat V A)] [EnrichedOrdinaryCategory V (EnrichedFunctorCat V A)]

local notation "EC" => EnrichedFunctorCat V A
local notation "γC" => MorphismProperty.Q (weakEquivalences (EnrichedFunctorCat V A))
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

-- This is the previously checked unit-graded word in the actual functor category.
example (d : PointsetData (V := V) (C := EC)) (q₁ q₂ : CofibrantReplacementData (C := EC))
    (r : FibrantReplacementData (C := EC)) {X Y : EC} (m : X ⟶ Y) :
    let h := compatibility d
    ((γV).map (eHomEquiv V (word q₁ r m)) ≫ (valueIso q₁ r h X Y).inv) ≫
        ((derivedChoiceIso q₁ q₂ r r h).hom.app (op ((γC).obj X))).app ((γC).obj Y) =
      (γV).map (eHomEquiv V (word q₂ r m)) ≫ (valueIso q₂ r h X Y).inv :=
  word_comparison d q₁ q₂ r m

-- Precompose on the first chosen localized Hom and then change the counit. The result
-- is the independently computed Q₂-action on the second original replacement word.
example (d : PointsetData (V := V) (C := EC)) (q₁ q₂ : CofibrantReplacementData (C := EC))
    (r : FibrantReplacementData (C := EC)) {X₀ X Y : EC} (f : X₀ ⟶ X) (m : X ⟶ Y) :
    let h := compatibility d
    (((γV).map (eHomEquiv V (word q₁ r m)) ≫ (valueIso q₁ r h X Y).inv) ≫
        ((derived q₁ r h).map ((γC).map f).op).app ((γC).obj Y)) ≫
        ((derivedChoiceIso q₁ q₂ r r h).hom.app (op ((γC).obj X₀))).app ((γC).obj Y) =
      (γV).map (eHomEquiv V (q₂.Q.map f ≫ word q₂ r m)) ≫ (valueIso q₂ r h X₀ Y).inv := by
  let h := compatibility d
  let θ := ((derivedChoiceIso q₁ q₂ r r h).hom.app (op ((γC).obj X₀))).app ((γC).obj Y)
  change (localizedWord d r q₁ m ≫ _) ≫ θ = _
  calc
    _ = localizedWord d r q₁ (f ≫ m) ≫ θ :=
      congrArg (fun k => k ≫ θ) (localizedWord_source d r q₁ f m)
    _ = localizedWord d r q₂ (f ≫ m) := word_comparison d q₁ q₂ r (f ≫ m)
    _ = _ := congrArg (fun k => (γV).map (eHomEquiv V k) ≫ (valueIso q₂ r h X₀ Y).inv)
      (word_source q₂ r f m).symm

end EnrichedFunctorWords

#print axioms EnrichedReplacementChoiceNaturality.originalToDerived_choice

end MathlibExtTest.EnrichedReplacementChoiceNaturality
