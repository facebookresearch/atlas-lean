/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenDerivedEnrichedComposition
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceIso

/-!
# Full derived enriched composition with coherent original replacement changes

A stated original reference Q/R pair supplies a bifibrant Hom presentation.
Every other original Q/R pair is compared with it through the actual common
replacement maps. Transport constructs its enrichment. The resulting full
Hom comparisons are enriched functors, preserve units and composition, and
satisfy the identity and three-choice cocycle equations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory Opposite

namespace HomotopicalAlgebra.DerivedEnrichedChoiceCoherence

open ChosenEnrichedHomLocalization

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization]
  [(weakEquivalences V).Q.LaxMonoidal]
  (q₀ : CofibrantReplacementData (C := C))
  (r₀ : FibrantReplacementData (C := C))

/-- Every Hom Iso is constructed from original replacement maps and the earned reference Iso. -/
def homIso (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C))
    (h : HomClassCompatibility (V := V) (C := C))
    (X Y : (weakEquivalences C).Localization) :
    ((derived q r h).obj (op X)).obj Y ≅
      (weakEquivalences V).Q.obj
        ((BifibrantEnrichedHomComparison.bifibrant q₀ r₀).obj
            (ChosenDerivedEnrichedComposition.sourceObject X) ⟶[V]
          (BifibrantEnrichedHomComparison.bifibrant q₀ r₀).obj
            (ChosenDerivedEnrichedComposition.sourceObject Y)) :=
  ((EnrichedReplacementChoiceIso.derivedChoiceIso q q₀ r r₀ h).app (op X)).app Y ≪≫
    ChosenDerivedEnrichedComposition.homIso q₀ r₀ h X Y

/-- Each original Q/R pair gets a constructed full enrichment through the same reference. -/
@[instance_reducible]
def enrichment (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C))
    (h : HomClassCompatibility (V := V) (C := C)) :
    EnrichedCategory (weakEquivalences V).Localization (weakEquivalences C).Localization := by
  let : EnrichedCategory (weakEquivalences V).Localization
      (weakEquivalences C).Localization :=
    ChosenDerivedEnrichedComposition.baseEnrichment (V := V) q₀ r₀
  exact Enriched.HomFamilyTransport.transport
    (fun X Y => ((derived q r h).obj (op X)).obj Y) (homIso q₀ r₀ q r h)

variable (q₁ q₂ q₃ : CofibrantReplacementData (C := C))
  (r₁ r₂ r₃ : FibrantReplacementData (C := C))

/-- The whole replacement-choice map is an enriched functor for the constructed enrichments. -/
def comparisonFunctor (h : HomClassCompatibility (V := V) (C := C)) :
    @EnrichedFunctor (weakEquivalences V).Localization _ _
      (weakEquivalences C).Localization (enrichment q₀ r₀ q₁ r₁ h)
      (weakEquivalences C).Localization (enrichment q₀ r₀ q₂ r₂ h) := by
  let : EnrichedCategory (weakEquivalences V).Localization
      (weakEquivalences C).Localization :=
    ChosenDerivedEnrichedComposition.baseEnrichment (V := V) q₀ r₀
  exact Enriched.HomFamilyTransport.comparisonFunctor
    (fun X Y => ((derived q₁ r₁ h).obj (op X)).obj Y) (homIso q₀ r₀ q₁ r₁ h)
    (fun X Y => ((derived q₂ r₂ h).obj (op X)).obj Y) (homIso q₀ r₀ q₂ r₂ h)

local notation "cmp(" q₁ "," r₁ "," q₂ "," r₂ "," h ")" =>
  @EnrichedFunctor.map (MorphismProperty.Localization (weakEquivalences V)) _ _
    (MorphismProperty.Localization (weakEquivalences C)) (enrichment q₀ r₀ q₁ r₁ h)
    (MorphismProperty.Localization (weakEquivalences C)) (enrichment q₀ r₀ q₂ r₂ h)
    (comparisonFunctor q₀ r₀ q₁ q₂ r₁ r₂ h)

/-- The full enriched map is the same coherent natural Iso on the derived mapping bifunctor. -/
theorem comparisonFunctor_map (h : HomClassCompatibility (V := V) (C := C))
    (X Y : (weakEquivalences C).Localization) :
    cmp(q₁, r₁, q₂, r₂, h) X Y =
      ((EnrichedReplacementChoiceIso.coherentIso q₁ q₂ r₁ r₂ q₀ r₀ h).hom.app (op X)).app Y := by
  change
    (((EnrichedReplacementChoiceIso.derivedChoiceIso q₁ q₀ r₁ r₀ h).hom.app (op X)).app Y ≫
      (ChosenDerivedEnrichedComposition.homIso q₀ r₀ h X Y).hom) ≫
        ((ChosenDerivedEnrichedComposition.homIso q₀ r₀ h X Y).inv ≫
          ((EnrichedReplacementChoiceIso.derivedChoiceIso q₂ q₀ r₂ r₀ h).inv.app (op X)).app Y) =
      ((EnrichedReplacementChoiceIso.derivedChoiceIso q₁ q₀ r₁ r₀ h).hom.app (op X)).app Y ≫
        ((EnrichedReplacementChoiceIso.derivedChoiceIso q₂ q₀ r₂ r₀ h).inv.app (op X)).app Y
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The comparison preserves the constructed full units. -/
theorem comparisonFunctor_identity (h : HomClassCompatibility (V := V) (C := C))
    (X : (weakEquivalences C).Localization) :
    @eId (weakEquivalences V).Localization _ _ (weakEquivalences C).Localization
        (enrichment q₀ r₀ q₁ r₁ h) X ≫
          cmp(q₁, r₁, q₂, r₂, h) X X =
      @eId (weakEquivalences V).Localization _ _ (weakEquivalences C).Localization
        (enrichment q₀ r₀ q₂ r₂ h) X :=
  @EnrichedFunctor.map_id (weakEquivalences V).Localization _ _
    (weakEquivalences C).Localization (enrichment q₀ r₀ q₁ r₁ h)
    (weakEquivalences C).Localization (enrichment q₀ r₀ q₂ r₂ h)
    (comparisonFunctor q₀ r₀ q₁ q₂ r₁ r₂ h) X

/-- The comparison preserves the complete tensor of Hom objects and composition. -/
theorem comparisonFunctor_composition (h : HomClassCompatibility (V := V) (C := C))
    (X Y Z : (weakEquivalences C).Localization) :
    @eComp (weakEquivalences V).Localization _ _ (weakEquivalences C).Localization
        (enrichment q₀ r₀ q₁ r₁ h) X Y Z ≫
          cmp(q₁, r₁, q₂, r₂, h) X Z =
      (cmp(q₁, r₁, q₂, r₂, h) X Y ⊗ₘ cmp(q₁, r₁, q₂, r₂, h) Y Z) ≫
          @eComp (weakEquivalences V).Localization _ _ (weakEquivalences C).Localization
            (enrichment q₀ r₀ q₂ r₂ h) X Y Z :=
  @EnrichedFunctor.map_comp (weakEquivalences V).Localization _ _
    (weakEquivalences C).Localization (enrichment q₀ r₀ q₁ r₁ h)
    (weakEquivalences C).Localization (enrichment q₀ r₀ q₂ r₂ h)
    (comparisonFunctor q₀ r₀ q₁ q₂ r₁ r₂ h) X Y Z

/-- Every full comparison with the same original replacement choice is the identity. -/
theorem comparisonFunctor_self (h : HomClassCompatibility (V := V) (C := C))
    (X Y : (weakEquivalences C).Localization) :
    cmp(q₁, r₁, q₁, r₁, h) X Y =
      𝟙 (((derived q₁ r₁ h).obj (op X)).obj Y) := by
  rw [comparisonFunctor_map, EnrichedReplacementChoiceIso.coherentIso_identity]
  rfl

/-- Every full comparison satisfies the three-choice cocycle equation. -/
theorem comparisonFunctor_cocycle (h : HomClassCompatibility (V := V) (C := C))
    (X Y : (weakEquivalences C).Localization) :
    cmp(q₁, r₁, q₂, r₂, h) X Y ≫ cmp(q₂, r₂, q₃, r₃, h) X Y =
      cmp(q₁, r₁, q₃, r₃, h) X Y := by
  rw [comparisonFunctor_map, comparisonFunctor_map, comparisonFunctor_map]
  have hIso := EnrichedReplacementChoiceIso.coherentIso_composition
    q₁ q₂ r₁ r₂ q₀ q₃ r₀ r₃ h
  exact congrArg (fun e => (e.hom.app (op X)).app Y) hIso

end HomotopicalAlgebra.DerivedEnrichedChoiceCoherence
