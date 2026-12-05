/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHOrdinaryPointChoice

/-!
# Client: replacement-choice invariance of pointed CGWH ordinary points

The ordinary Hom ↔ derived enriched point bijections of the actual and the iterated/horn pairs of
pointed CGWH replacements are compared through the replacement-choice enriched functor and its
inverse, on morphisms of the pointed homotopy category and on original pointed maps.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHOrdinaryPointChoiceClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The enriched comparison is the derived replacement-choice isomorphism on each Hom. -/
example (X Y : Ho) :
    hornChoiceMap.{0, 0} X Y =
      ((derivedChoiceIso cofibrantReplacement iteratedCofibrantReplacement fibrantReplacement
        hornFibrantReplacement selfHomClassCompatibility).hom.app (op X)).app Y :=
  rfl

/-- The inverse enriched comparison is the inverse derived isomorphism on each Hom. -/
example (X Y : Ho) :
    hornChoiceInverseMap.{0, 0} X Y =
      ((derivedChoiceIso cofibrantReplacement iteratedCofibrantReplacement fibrantReplacement
        hornFibrantReplacement selfHomClassCompatibility).inv.app (op X)).app Y :=
  replacementChoiceFunctor_reverse_map _ _ _ _ _ X Y

/-- The two enriched comparisons are mutually inverse enriched functors. -/
example :
    @EnrichedFunctor.comp (Ho) _ _ (Ho) (Ho) (Ho)
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
        hornChoiceFunctor.{0, 0} hornChoiceInverse =
      @EnrichedFunctor.id (Ho) _ _ (Ho)
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) :=
  replacementChoiceFunctor_comp_reverse _ _ _ _ _

/-- Each iterated/horn point of a morphism of the pointed homotopy category comes from a unique
morphism. -/
example (X Y : Ho)
    (p : 𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{0, 0}) iteratedCofibrantReplacement
      hornFibrantReplacement selfHomClassCompatibility).obj (op X)).obj Y) :
    ∃! f : X ⟶ Y, ordinaryPoint iteratedCofibrantReplacement hornFibrantReplacement
      selfHomClassCompatibility f = p := by
  obtain ⟨f, hf⟩ := (hornOrdinaryPoint_bijective X Y).2 p
  exact ⟨f, hf, fun g hg ↦ (hornOrdinaryPoint_bijective X Y).1 (hg.trans hf.symm)⟩

/-- On points, the inverse comparison inverts the forward comparison. -/
example {X Y : Ho} (f : X ⟶ Y) :
    (hornOrdinaryPointEquiv X Y).symm
        (ordinaryPointEquiv X Y f ≫ hornChoiceMap.{0, 0} X Y) = f := by
  rw [ordinaryPointEquiv_comp_choice, Equiv.symm_apply_apply]

/-- The ordinary point functors of the two pairs agree through the inverse comparison. -/
example :
    ordinaryPointFunctor iteratedCofibrantReplacement.{0, 0} hornFibrantReplacement
        selfHomClassCompatibility ⋙
      @EnrichedFunctor.forget (Ho) _ _ (Ho)
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        (Ho) (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
        hornChoiceInverse ≅
        ordinaryPointFunctor cofibrantReplacement fibrantReplacement selfHomClassCompatibility :=
  ordinaryPointFunctor_choice _ _ _ _ _

/-- The iterated/horn point of an original pointed map, and its literal round trip. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    hornOrdinaryPointEquiv _ _ ((π).map f) =
      (π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y := by
  rw [hornOrdinaryPointEquiv_apply, hornOrdinaryPoint_map]

example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    ((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y) ≫
      hornChoiceInverseMap.{0, 0} _ _ =
    (π).map (MonoidalClosed.curry' f) ≫
      ((originalToDerived cofibrantReplacement fibrantReplacement
        selfHomClassCompatibility).app (op X)).app Y := by
  rw [← hornOrdinaryPoint_map, ← hornOrdinaryPointEquiv_apply,
    hornOrdinaryPointEquiv_comp_inverse, ordinaryPointEquiv_apply, ordinaryPoint_map]

example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    (ordinaryPointEquiv _ _).symm (ordinaryPointEquiv _ _ ((π).map f) ≫
        hornChoiceMap.{0, 0} _ _ ≫
          hornChoiceInverseMap.{0, 0} _ _) =
      (π).map f := by
  rw [ordinaryPointEquiv_roundTrip, Equiv.symm_apply_apply]

example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    (ordinaryPointEquiv _ _).symm (hornOrdinaryPointEquiv _ _ ((π).map f) ≫
        hornChoiceInverseMap.{0, 0} _ _) =
      (π).map f :=
  ordinaryPointEquiv_symm_roundTrip_map f

end PointedCGWHOrdinaryPointChoiceClient

end
