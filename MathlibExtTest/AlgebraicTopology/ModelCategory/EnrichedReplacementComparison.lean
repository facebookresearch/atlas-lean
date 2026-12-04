/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementComparison
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# Actual units for changed replacement maps

Change the actual counit and unit independently. Evaluate the enriched functor on the
first chosen identity and check it in the second coordinates against the literal new
point-set word. The composition client uses both full generalized inputs at arbitrary
localized objects of the independently constructed enrichments.
-/

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite HomotopicalAlgebra
open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open EnrichedReplacementChoiceNaturality EnrichedHomClassesFromAdjunctions

namespace MathlibExtTest.EnrichedReplacementComparison

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (d : PointsetData (V := V) (C := C))
  (q q₂ : CofibrantReplacementData (C := C)) (r r₂ : FibrantReplacementData (C := C))

local notation "h" => compatibility d

private abbrev mapped (X Y : HC) :=
  @EnrichedFunctor.map HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h)
    (replacementChoiceFunctor q r h q₂ r₂) X Y

private def twistQ (a : q.Q ≅ q.Q) : CofibrantReplacementData (C := C) where
  Q := q.Q
  q := a.hom ≫ q.q
  q_cofibrant := q.q_cofibrant
  q_trivialFibration X := by
    change trivialFibrations C (a.hom.app X ≫ q.q.app X)
    exact (trivialFibrations C).comp_mem _ _ (mem_trivialFibrations _) (q.q_trivialFibration X)

private def twistR (b : r.R ≅ r.R) : FibrantReplacementData (C := C) where
  R := r.R
  r := r.r ≫ b.hom
  r_fibrant := r.r_fibrant
  r_trivialCofibration X := by
    change trivialCofibrations C (r.r.app X ≫ b.hom.app X)
    exact (trivialCofibrations C).comp_mem _ _ (r.r_trivialCofibration X)
      (mem_trivialCofibrations _)

example (X : C) (a : q.Q ≅ q.Q) (b : r.R ≅ r.R)
    (differentQ : a.hom.app X ≫ q.q.app X ≠ q.q.app X)
    (differentR : r.r.app X ≫ b.hom.app X ≠ r.r.app X) :
    twistQ q a ≠ q ∧ twistR r b ≠ r ∧
      @eId HV _ _ HC (enrichment q r h) ((γC).obj X) ≫
        mapped d q (twistQ q a) r (twistR r b) ((γC).obj X) ((γC).obj X) ≫
        (valueIso (twistQ q a) (twistR r b) h X X).hom =
      Functor.LaxMonoidal.ε γV ≫
        (γV).map (eHomEquiv V (a.hom.app X ≫ q.q.app X ≫ r.r.app X ≫ b.hom.app X)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    have same : ∀ (l t : CofibrantReplacementData (C := C)), l = t → HEq l.q t.q := by
      intro lhs rhs he
      subst rhs
      rfl
    exact differentQ (congrArg (fun t : q.Q ⟶ 𝟭 C => t.app X)
      (eq_of_heq (same (twistQ q a) q eq)))
  · intro eq
    have same : ∀ (l t : FibrantReplacementData (C := C)), l = t → HEq l.r t.r := by
      intro lhs rhs he
      subst rhs
      rfl
    exact differentR (congrArg (fun t : 𝟭 C ⟶ r.R => t.app X)
      (eq_of_heq (same (twistR r b) r eq)))
  · let q' := twistQ q a
    let r' := twistR r b
    let coord := valueIso q' r' h X X
    have keeps := @EnrichedFunctor.map_id HV _ _ HC (enrichment q r h) HC (enrichment q' r' h)
      (replacementChoiceFunctor q r h q' r') ((γC).obj X)
    have word : q'.q.app X ≫ r'.r.app X = a.hom.app X ≫ q.q.app X ≫ r.r.app X ≫ b.hom.app X := by
      change (a.hom.app X ≫ q.q.app X) ≫ (r.r.app X ≫ b.hom.app X) = _
      exact Category.assoc _ _ _
    calc
      _ = @eId HV _ _ HC (enrichment q' r' h) ((γC).obj X) ≫ coord.hom :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ coord.hom) keeps)
      _ = Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q'.q.app X ≫ r'.r.app X)) :=
        identity_valueIso q' r' h X
      _ = _ := congrArg (fun m => Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V m)) word

example (X Y Z : HC) {M N : HV} (a : M ⟶ ((derived q r h).obj (op X)).obj Y)
    (b : N ⟶ ((derived q r h).obj (op Y)).obj Z) :
    (a ⊗ₘ b) ≫ @eComp HV _ _ HC (enrichment q r h) X Y Z ≫ mapped d q q₂ r r₂ X Z =
      ((a ≫ mapped d q q₂ r r₂ X Y) ⊗ₘ (b ≫ mapped d q q₂ r r₂ Y Z)) ≫
        @eComp HV _ _ HC (enrichment q₂ r₂ h) X Y Z := by
  have law := @EnrichedFunctor.map_comp HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h)
    (replacementChoiceFunctor q r h q₂ r₂) X Y Z
  change @eComp HV _ _ HC (enrichment q r h) X Y Z ≫ mapped d q q₂ r r₂ X Z =
    (mapped d q q₂ r r₂ X Y ⊗ₘ mapped d q q₂ r r₂ Y Z) ≫
      @eComp HV _ _ HC (enrichment q₂ r₂ h) X Y Z at law
  calc
    _ = (a ⊗ₘ b) ≫ (mapped d q q₂ r r₂ X Y ⊗ₘ mapped d q q₂ r r₂ Y Z) ≫
        @eComp HV _ _ HC (enrichment q₂ r₂ h) X Y Z :=
      congrArg (fun k => (a ⊗ₘ b) ≫ k) law
    _ = _ := tensorHom_comp_tensorHom_assoc a b _ _ _

#print axioms EnrichedReplacementChoiceNaturality.identity_valueIso
#print axioms EnrichedReplacementChoiceNaturality.originalToDerived_map_id
#print axioms EnrichedReplacementChoiceNaturality.derivedChoiceIso_map_id
#print axioms EnrichedReplacementChoiceNaturality.replacementChoiceFunctor

end MathlibExtTest.EnrichedReplacementComparison
