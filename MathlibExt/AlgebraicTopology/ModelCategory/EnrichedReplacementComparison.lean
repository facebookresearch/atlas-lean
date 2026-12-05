/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementOuterComposition

/-!
# The enriched comparison of independently chosen derived Homs

The original full Hom maps the projected identity to the independently defined chosen
unit. Its compatibility with the actual replacement comparison proves unit preservation.
Together with the separately proved composition law, this gives an identity-on-object
comparison of the chosen enrichments. No equality of enriched structures is asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (h : HomClassCompatibility (V := V) (C := C))
  (q₂ : CofibrantReplacementData (C := C)) (r₂ : FibrantReplacementData (C := C))

/-- The actual replacement-choice comparison preserves the independently constructed units. -/
theorem derivedChoiceIso_map_id (X : HC) :
    @eId HV _ _ HC (enrichment q r h) X ≫
        ((derivedChoiceIso q q₂ r r₂ h).hom.app (op X)).app X =
      @eId HV _ _ HC (enrichment q₂ r₂ h) X := by
  obtain ⟨X, rfl⟩ := (Localization.Construction.objEquiv (weakEquivalences C)).surjective X
  let p := Functor.LaxMonoidal.ε γV ≫ (γV).map (eId V X)
  let first := ((originalToDerived q r h).app (op X)).app X
  let second := ((originalToDerived q₂ r₂ h).app (op X)).app X
  let cmp := ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj X)
  have square : first ≫ cmp = second :=
    congrArg (fun t => (t.app (op X)).app X) (originalToDerived_choice q q₂ r r₂ h)
  have first_unit : p ≫ first = @eId HV _ _ HC (enrichment q r h) ((γC).obj X) :=
    (Category.assoc _ _ _).trans (originalToDerived_map_id q r h X)
  have second_unit : p ≫ second = @eId HV _ _ HC (enrichment q₂ r₂ h) ((γC).obj X) :=
    (Category.assoc _ _ _).trans (originalToDerived_map_id q₂ r₂ h X)
  change @eId HV _ _ HC (enrichment q r h) ((γC).obj X) ≫ cmp =
    @eId HV _ _ HC (enrichment q₂ r₂ h) ((γC).obj X)
  calc
    _ = (p ≫ first) ≫ cmp := congrArg (· ≫ cmp) first_unit.symm
    _ = p ≫ first ≫ cmp := Category.assoc _ _ _
    _ = p ≫ second := congrArg (p ≫ ·) square
    _ = _ := second_unit

/-- The original replacement-choice maps are enriched for the enrichments of their respective
choices. The object map is the identity; the Hom map is exactly `derivedChoiceIso.hom`. -/
def replacementChoiceFunctor :
    @EnrichedFunctor HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h) :=
  @EnrichedFunctor.mk HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h) id
    (fun X Y => ((derivedChoiceIso q q₂ r r₂ h).hom.app (op X)).app Y)
    (derivedChoiceIso_map_id q r h q₂ r₂) (derivedChoiceIso_map_comp q r h q₂ r₂)

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
