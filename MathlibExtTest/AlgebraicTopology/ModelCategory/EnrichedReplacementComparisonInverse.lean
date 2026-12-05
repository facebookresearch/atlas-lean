/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementComparisonInverse
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# Literal object and Hom maps of the inverse comparison

Changing the actual counit at a supplied object changes the replacement record. The test
checks both enriched object maps and evaluates the two full Hom maps against the actual
natural isomorphism and its inverse. A second test checks both round trips on arbitrary
generalized inputs, using the full enriched functor equations.
-/

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory Opposite HomotopicalAlgebra
open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open EnrichedReplacementChoiceNaturality EnrichedHomClassesFromAdjunctions

namespace MathlibExtTest.EnrichedReplacementComparisonInverse

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)

variable (d : PointsetData (V := V) (C := C))
  (q q₂ : CofibrantReplacementData (C := C)) (r r₂ : FibrantReplacementData (C := C))

local notation "h" => compatibility d

private abbrev mapped (X Y : HC) :=
  @EnrichedFunctor.map HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h)
    (replacementChoiceFunctor q r h q₂ r₂) X Y

private def changedCounit (a : q.Q ≅ q.Q) : CofibrantReplacementData (C := C) where
  Q := q.Q
  q := a.hom ≫ q.q
  q_cofibrant := q.q_cofibrant
  q_trivialFibration X := by
    change trivialFibrations C (a.hom.app X ≫ q.q.app X)
    exact (trivialFibrations C).comp_mem _ _ (mem_trivialFibrations _) (q.q_trivialFibration X)

example (A : C) (Y : HC) (a : q.Q ≅ q.Q) (different : a.hom.app A ≫ q.q.app A ≠ q.q.app A) :
    let X := (γC).obj A
    let q' := changedCounit q a
    q' ≠ q ∧
      @EnrichedFunctor.obj HV _ _ HC (enrichment q r h) HC (enrichment q' r h)
        (replacementChoiceFunctor q r h q' r) X = X ∧
      @EnrichedFunctor.obj HV _ _ HC (enrichment q' r h) HC (enrichment q r h)
        (replacementChoiceFunctor q' r h q r) X = X ∧
      mapped d q q' r r X Y = ((derivedChoiceIso q q' r r h).hom.app (op X)).app Y ∧
      mapped d q' q r r X Y = ((derivedChoiceIso q q' r r h).inv.app (op X)).app Y := by
  refine ⟨?_, rfl, rfl, rfl, replacementChoiceFunctor_reverse_map q r h (changedCounit q a) r
    ((γC).obj A) Y⟩
  intro eq
  have same : ∀ (l t : CofibrantReplacementData (C := C)), l = t → HEq l.q t.q := by
    intro lhs rhs he
    subst rhs
    rfl
  exact different (congrArg (fun t : q.Q ⟶ 𝟭 C => t.app A)
    (eq_of_heq (same (changedCounit q a) q eq)))

example (X Y : HC) {M N : HV} (a : M ⟶ ((derived q r h).obj (op X)).obj Y)
    (b : N ⟶ ((derived q₂ r₂ h).obj (op X)).obj Y) :
    (a ≫ mapped d q q₂ r r₂ X Y ≫ mapped d q₂ q r₂ r X Y = a) ∧
      (b ≫ mapped d q₂ q r₂ r X Y ≫ mapped d q q₂ r r₂ X Y = b) := by
  have same_map : ∀ (E : EnrichedCategory HV HC)
      (F G : @EnrichedFunctor HV _ _ HC E HC E), F = G →
        HEq (@EnrichedFunctor.map HV _ _ HC E HC E F X Y)
          (@EnrichedFunctor.map HV _ _ HC E HC E G X Y) := by
    intro E F G eq
    subst G
    rfl
  let both₁ := @EnrichedFunctor.comp HV _ _ HC HC HC (enrichment q r h) (enrichment q₂ r₂ h)
    (enrichment q r h) (replacementChoiceFunctor q r h q₂ r₂)
    (replacementChoiceFunctor q₂ r₂ h q r)
  let both₂ := @EnrichedFunctor.comp HV _ _ HC HC HC (enrichment q₂ r₂ h) (enrichment q r h)
    (enrichment q₂ r₂ h) (replacementChoiceFunctor q₂ r₂ h q r)
    (replacementChoiceFunctor q r h q₂ r₂)
  have first : mapped d q q₂ r r₂ X Y ≫ mapped d q₂ q r₂ r X Y = 𝟙 _ :=
    eq_of_heq (same_map (enrichment q r h) both₁ (@EnrichedFunctor.id HV _ _ HC (enrichment q r h))
      (replacementChoiceFunctor_comp_reverse q r h q₂ r₂))
  have second : mapped d q₂ q r₂ r X Y ≫ mapped d q q₂ r r₂ X Y = 𝟙 _ :=
    eq_of_heq (same_map (enrichment q₂ r₂ h) both₂
      (@EnrichedFunctor.id HV _ _ HC (enrichment q₂ r₂ h))
      (replacementChoiceFunctor_reverse_comp q r h q₂ r₂))
  exact ⟨(congrArg (a ≫ ·) first).trans (Category.comp_id _),
    (congrArg (b ≫ ·) second).trans (Category.comp_id _)⟩

#print axioms EnrichedReplacementChoiceNaturality.replacementChoiceFunctor_refl
#print axioms EnrichedReplacementChoiceNaturality.replacementChoiceFunctor_trans
#print axioms EnrichedReplacementChoiceNaturality.replacementChoiceFunctor_reverse_map
#print axioms EnrichedReplacementChoiceNaturality.replacementChoiceFunctor_comp_reverse
#print axioms EnrichedReplacementChoiceNaturality.replacementChoiceFunctor_reverse_comp

end MathlibExtTest.EnrichedReplacementComparisonInverse
