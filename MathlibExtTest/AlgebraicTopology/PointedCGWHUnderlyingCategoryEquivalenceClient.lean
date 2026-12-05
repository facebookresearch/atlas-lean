/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingCategoryEquivalence

/-!
# Client: the pointed homotopy category and the underlying categories of its derived
self-enrichments

The equivalences of the pointed homotopy category with the underlying ordinary categories of the
actual and iterated/horn derived self-enrichments, and the comparison between them through the
enriched comparison and its exact inverse, are exercised on objects, on morphisms of the
pointed homotopy category and on original pointed maps.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingCategoryEquivalenceClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- Both equivalences are the identity on objects. -/
example (X : Ho) :
    underlyingEquivalence.{0, 0}.functor.obj X = X ∧
      hornUnderlyingEquivalence.{0, 0}.functor.obj X = X :=
  ⟨rfl, rfl⟩

/-- Both inverses are the identity on objects. -/
example (X : Ho) :
    underlyingEquivalence.{0, 0}.inverse.obj X = X ∧
      hornUnderlyingEquivalence.{0, 0}.inverse.obj X = X :=
  ⟨rfl, rfl⟩

/-- On an original pointed map, the actual equivalence gives the projected curry followed by the
map from the original based mapping object. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    underlyingEquivalence.functor.map ((π).map f) =
      @ForgetEnrichment.homOf (Ho) (Ho) _ _
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ _
        ((π).map (MonoidalClosed.curry' f) ≫
          ((originalToDerived cofibrantReplacement fibrantReplacement
            selfHomClassCompatibility).app (op X)).app Y) := by
  rw [underlyingEquivalence_functor_map, ordinaryPointEquiv_apply, ordinaryPoint_map]

/-- The inverse of the actual equivalence returns that point to the original map. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    underlyingEquivalence.inverse.map
        (@ForgetEnrichment.homOf (Ho) (Ho) _ _
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
          ((π).obj X) ((π).obj Y)
          ((π).map (MonoidalClosed.curry' f) ≫
            ((originalToDerived cofibrantReplacement fibrantReplacement
              selfHomClassCompatibility).app (op X)).app Y)) = (π).map f := by
  rw [underlyingEquivalence_inverse_map, ← ordinaryPoint_map, ← ordinaryPointEquiv_apply]
  exact Equiv.symm_apply_apply _ _

/-- On an original pointed map, the iterated/horn equivalence gives the projected curry followed
by the map from the original based mapping object of the iterated/horn pair. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    hornUnderlyingEquivalence.functor.map ((π).map f) =
      @ForgetEnrichment.homOf (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility) _ _
        ((π).map (MonoidalClosed.curry' f) ≫
          ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
            selfHomClassCompatibility).app (op X)).app Y) := by
  rw [hornUnderlyingEquivalence_functor_map, hornOrdinaryPointEquiv_apply, hornOrdinaryPoint_map]

/-- The comparison of underlying categories carries the actual image of an original map to its
iterated/horn image. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    hornUnderlyingCategoryEquivalence.functor.map
        (underlyingEquivalence.functor.map ((π).map f)) =
      hornUnderlyingEquivalence.functor.map ((π).map f) := by
  rw [underlyingEquivalence_functor_map, hornUnderlyingEquivalence_functor_map]
  exact congrArg (@ForgetEnrichment.homOf (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement
    hornFibrantReplacement selfHomClassCompatibility) _ _)
    (ordinaryPointEquiv_comp_choice ((π).map f))

/-- The inverse comparison carries the iterated/horn image of an original map back to its actual
image, and the actual inverse then returns the original map. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    underlyingEquivalence.inverse.map (hornUnderlyingCategoryEquivalence.inverse.map
      (hornUnderlyingEquivalence.functor.map ((π).map f))) = (π).map f := by
  change (ordinaryPointEquiv _ _).symm (ordinaryPoint iteratedCofibrantReplacement
    hornFibrantReplacement selfHomClassCompatibility ((π).map f) ≫ hornChoiceInverseMap _ _) =
      (π).map f
  rw [← hornOrdinaryPointEquiv_apply]
  exact ordinaryPointEquiv_symm_roundTrip_map f

/-- On every morphism of the iterated/horn underlying category, the inverse of the actual
equivalence after the inverse comparison is the inverse of the iterated/horn equivalence. -/
example (X Y : Ho)
    (g : @ForgetEnrichment.of (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement.{0, 0}
      hornFibrantReplacement selfHomClassCompatibility) X ⟶
        @ForgetEnrichment.of (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement
          hornFibrantReplacement selfHomClassCompatibility) Y) :
    (ordinaryPointEquiv X Y).symm
        (@ForgetEnrichment.homTo (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement
          hornFibrantReplacement selfHomClassCompatibility) _ _ g ≫ hornChoiceInverseMap X Y) =
      (pointEquivOfBijective iteratedCofibrantReplacement hornFibrantReplacement
        hornOrdinaryPoint_bijective X Y).symm
        (@ForgetEnrichment.homTo (Ho) (Ho) _ _ (enrichment iteratedCofibrantReplacement
          hornFibrantReplacement selfHomClassCompatibility) _ _ g) :=
  ordinaryPointEquiv_symm_comp_inverse X Y _

/-- The two inverse functors are isomorphic through the inverse comparison. -/
example : hornUnderlyingCategoryEquivalence.{0, 0}.inverse ⋙ underlyingEquivalence.inverse ≅
    hornUnderlyingEquivalence.inverse :=
  hornUnderlyingEquivalence_inverseIso

/-- The unit and counit of both equivalences have identity components. -/
example (X : Ho) (Y : DerivedUnderlying cofibrantReplacement.{0, 0} fibrantReplacement) :
    underlyingEquivalence.unitIso.app X = Iso.refl X ∧
      underlyingEquivalence.counitIso.app Y = Iso.refl Y :=
  ⟨underlyingEquivalence_unitIso_app X, underlyingEquivalence_counitIso_app Y⟩

/-- The iterated/horn equivalence is the actual equivalence followed by the comparison. -/
example : hornUnderlyingEquivalence.{0, 0}.functor ≅
    (underlyingEquivalence.trans hornUnderlyingCategoryEquivalence).functor :=
  hornUnderlyingEquivalence_functorIso

end PointedCGWHUnderlyingCategoryEquivalenceClient

end
