/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementComparison
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceCocycle

/-!
# Literal inverses of the enriched replacement comparisons

The actual unit- and composition-preserving comparisons compose as enriched functors.
The choice cocycle verifies the full Hom maps, and the object maps are literally the
identity. The reverse comparison is the inverse functor, with the original inverse
Hom isomorphisms as its maps. No equality of the enrichments or identification with
ordinary homotopy-category morphisms is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)

variable (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (h : HomClassCompatibility (V := V) (C := C))
  (q₂ : CofibrantReplacementData (C := C)) (r₂ : FibrantReplacementData (C := C))

/-- The actual comparison with the same choice is the enriched identity functor. -/
theorem replacementChoiceFunctor_refl :
    replacementChoiceFunctor q r h q r = @EnrichedFunctor.id HV _ _ HC (enrichment q r h) := by
  apply @EnrichedFunctor.ext HV _ _ HC HC (enrichment q r h) (enrichment q r h)
    (replacementChoiceFunctor q r h q r) (@EnrichedFunctor.id HV _ _ HC (enrichment q r h))
    (fun _ => rfl)
  intro X Y
  change ((derivedChoiceIso q q r r h).hom.app (op X)).app Y ≫ 𝟙 _ = 𝟙 _
  rw [Category.comp_id]
  exact congrArg (fun i => (i.hom.app (op X)).app Y) (derivedChoiceIso_refl q r h)

/-- The cocycle of the actual choice maps holds for the full enriched functors. -/
theorem replacementChoiceFunctor_trans
    (q₃ : CofibrantReplacementData (C := C)) (r₃ : FibrantReplacementData (C := C)) :
    @EnrichedFunctor.comp HV _ _ HC HC HC (enrichment q r h) (enrichment q₂ r₂ h)
        (enrichment q₃ r₃ h) (replacementChoiceFunctor q r h q₂ r₂)
        (replacementChoiceFunctor q₂ r₂ h q₃ r₃) = replacementChoiceFunctor q r h q₃ r₃ := by
  let first := @EnrichedFunctor.comp HV _ _ HC HC HC (enrichment q r h) (enrichment q₂ r₂ h)
    (enrichment q₃ r₃ h) (replacementChoiceFunctor q r h q₂ r₂)
    (replacementChoiceFunctor q₂ r₂ h q₃ r₃)
  let last := replacementChoiceFunctor q r h q₃ r₃
  change first = last
  apply @EnrichedFunctor.ext HV _ _ HC HC (enrichment q r h) (enrichment q₃ r₃ h) first last
    (fun _ => rfl)
  intro X Y
  change (((derivedChoiceIso q q₂ r r₂ h).hom.app (op X)).app Y ≫
      ((derivedChoiceIso q₂ q₃ r₂ r₃ h).hom.app (op X)).app Y) ≫ 𝟙 _ =
    ((derivedChoiceIso q q₃ r r₃ h).hom.app (op X)).app Y
  rw [Category.comp_id]
  exact congrArg (fun i => (i.hom.app (op X)).app Y) (derivedChoiceIso_trans q q₂ q₃ r r₂ r₃ h)

/-- The reversed comparison uses exactly the inverse Hom maps of the forward comparison. -/
theorem replacementChoiceFunctor_reverse_map (X Y : HC) :
    @EnrichedFunctor.map HV _ _ HC (enrichment q₂ r₂ h) HC (enrichment q r h)
        (replacementChoiceFunctor q₂ r₂ h q r) X Y =
      ((derivedChoiceIso q q₂ r r₂ h).inv.app (op X)).app Y := by
  let forward := ((derivedChoiceIso q q₂ r r₂ h).app (op X)).app Y
  let backward := ((derivedChoiceIso q₂ q r₂ r h).hom.app (op X)).app Y
  have cancel : forward.hom ≫ backward = 𝟙 _ :=
    congrArg (fun i => (i.hom.app (op X)).app Y)
      ((derivedChoiceIso_trans q q₂ q r r₂ r h).trans (derivedChoiceIso_refl q r h))
  change backward = forward.inv
  exact (cancel_epi forward.hom).mp (cancel.trans forward.hom_inv_id.symm)

/-- Forward then reverse is literally the identity on the first chosen enrichment. -/
theorem replacementChoiceFunctor_comp_reverse :
    @EnrichedFunctor.comp HV _ _ HC HC HC (enrichment q r h) (enrichment q₂ r₂ h)
        (enrichment q r h) (replacementChoiceFunctor q r h q₂ r₂)
        (replacementChoiceFunctor q₂ r₂ h q r) = @EnrichedFunctor.id HV _ _ HC (enrichment q r h) :=
  (replacementChoiceFunctor_trans q r h q₂ r₂ q r).trans (replacementChoiceFunctor_refl q r h)

/-- Reverse then forward is literally the identity on the second chosen enrichment. -/
theorem replacementChoiceFunctor_reverse_comp :
    @EnrichedFunctor.comp HV _ _ HC HC HC (enrichment q₂ r₂ h) (enrichment q r h)
        (enrichment q₂ r₂ h) (replacementChoiceFunctor q₂ r₂ h q r)
        (replacementChoiceFunctor q r h q₂ r₂) =
      @EnrichedFunctor.id HV _ _ HC (enrichment q₂ r₂ h) :=
  replacementChoiceFunctor_comp_reverse q₂ r₂ h q r

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
