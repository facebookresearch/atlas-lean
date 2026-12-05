/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHOrdinaryPointAdequacy
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedDerivedPointFunctor

/-!
# Client: ordinary points of the pointed CGWH derived self-enrichment

The representing arrow of the derived self-enrichment of pointed CGWH spaces is the derived right
unitor; its unit word, invertibility and the resulting bijection between ordinary morphisms and
points of derived self-enriched Homs are exercised on original pointed objects and maps.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWHOrdinaryPointAdequacyClient

open PointedCGWH DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The representing arrow is the derived right unitor. -/
example (X : Ho) :
    ordinaryPointUnitAdjoint cofibrantReplacement.{0, 0} fibrantReplacement
        selfHomClassCompatibility X (derivedSmashHomAdjunction X) (derivedHomTransportAt X) =
      (derivedRightUnitor cofibrantReplacement).hom.app X :=
  unitAdjoint_eq_rightUnitor X

/-- The unit comparison of the projection is the identity, so the right unitor of an original
pointed space has, in original coordinates, the projected literal Q/R unit word. -/
example (X₀ : PointedCGWH.{0, 0}) :
    localizedPointHomEquiv cofibrantReplacement fibrantReplacement selfHomClassCompatibility
          ((π).obj X₀) (derivedSmashHomAdjunction _) (derivedHomTransportAt _) ((π).obj X₀)
          ((derivedRightUnitor cofibrantReplacement).hom.app ((π).obj X₀)) ≫
        (valueIso cofibrantReplacement fibrantReplacement selfHomClassCompatibility X₀ X₀).hom =
      (π).map (eHomEquiv PointedCGWH.{0, 0}
        (cofibrantReplacement.q.app X₀ ≫ fibrantReplacement.r.app X₀)) := by
  rw [rightUnitor_unitWord]
  exact Category.id_comp _

/-- Ordinary morphisms are exactly the points of the derived self-enriched Hom. -/
noncomputable def pointEquiv (X Y : Ho) :
    (X ⟶ Y) ≃ (𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{0, 0}) cofibrantReplacement
      fibrantReplacement selfHomClassCompatibility).obj (op X)).obj Y) :=
  Equiv.ofBijective _ (ordinaryPoint_bijective X Y)

/-- The identity corresponds to the chosen enriched unit. -/
example (X : Ho) :
    pointEquiv X X (𝟙 X) =
      @eId (Ho) _ _ (Ho)
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) X :=
  ordinaryPoint_id _ _ _ X

/-- Composition corresponds to enriched composition of points. -/
example {X Y Z : Ho} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (λ_ (𝟙_ (Ho))).inv ≫ (pointEquiv X Y f ⊗ₘ pointEquiv Y Z g) ≫
        @eComp (Ho) _ _ (Ho)
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) X Y Z =
      pointEquiv X Z (f ≫ g) :=
  ordinaryPoint_comp _ _ _ f g

/-- On an original pointed map, the point is the projected curry followed by the map from the
original based mapping object. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    pointEquiv ((π).obj X) ((π).obj Y) ((π).map f) =
      (π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y :=
  ordinaryPoint_map f

/-- Every point of a derived self-enriched Hom between original pointed spaces comes from a
unique morphism of the pointed homotopy category. -/
example (X Y : PointedCGWH.{0, 0})
    (p : 𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{0, 0}) cofibrantReplacement fibrantReplacement
      selfHomClassCompatibility).obj (op ((π).obj X))).obj ((π).obj Y)) :
    ∃! f : (π).obj X ⟶ (π).obj Y,
      ordinaryPoint cofibrantReplacement fibrantReplacement selfHomClassCompatibility f = p := by
  obtain ⟨f, hf⟩ := (ordinaryPoint_bijective _ _).2 p
  exact ⟨f, hf, fun g hg => (ordinaryPoint_bijective _ _).1 (hg.trans hf.symm)⟩

end PointedCGWHOrdinaryPointAdequacyClient
