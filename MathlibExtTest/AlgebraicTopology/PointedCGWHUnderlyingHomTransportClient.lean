/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingHomTransport

/-!
# Client: transport of pointed CGWH homotopy maps along the free pointed space adjunction

The transports of points of the actual and iterated/horn derived self-enriched Homs out of a
free pointed space to CGWH homotopy maps are exercised on original pointed maps, through the
enriched comparison and its inverse, and against the two native equivalences with the
underlying categories.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingHomTransportClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

variable (A : CGWH.{0, 0}) [IsCofibrant A]

/-- The point of an original pointed map out of `A₊` is transported to `π` of its adjunct. -/
example {Y : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj A ⟶ Y) :
    pointHomTransport A Y ((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj A))).app Y) =
      (πC).map (basepointAdjunction.homEquiv A Y f) :=
  pointHomTransport_map A f

/-- The same for the iterated/horn point. -/
example {Y : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj A ⟶ Y) :
    hornPointHomTransport A Y ((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj A))).app Y) =
      (πC).map (basepointAdjunction.homEquiv A Y f) :=
  hornPointHomTransport_map A f

/-- The actual point of an original map, carried by the enriched comparison, has the same
transport. -/
example {Y : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj A ⟶ Y) :
    hornPointHomTransport A Y (((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj A))).app Y) ≫
            hornChoiceMap _ _) =
      (πC).map (basepointAdjunction.homEquiv A Y f) := by
  rw [hornPointHomTransport_choice, pointHomTransport_map]

/-- The iterated/horn point of an original map, carried back by the inverse comparison, has the
same transport. -/
example {Y : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj A ⟶ Y) :
    pointHomTransport A Y (((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj A))).app Y) ≫
            hornChoiceInverseMap _ _) =
      (πC).map (basepointAdjunction.homEquiv A Y f) := by
  rw [pointHomTransport_inverse, hornPointHomTransport_map]

/-- Naturality in an original pointed target map, on the point of an original map. -/
example {Y Y' : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj A ⟶ Y) (g : Y ⟶ Y') :
    pointHomTransport A Y' (((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj A))).app Y) ≫
          ((derived (V := PointedCGWH.{0, 0}) cofibrantReplacement fibrantReplacement
            selfHomClassCompatibility).obj (op _)).map ((π).map g)) =
      (πC).map (basepointAdjunction.homEquiv A Y' (f ≫ g)) := by
  rw [pointHomTransport_naturality, pointHomTransport_map, ← (πC).map_comp,
    Adjunction.homEquiv_naturality_right]

/-- The transport of the image under the actual equivalence of a projected original map. -/
example {Y : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj A ⟶ Y) :
    pointHomTransport A Y (@ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ _
        (underlyingEquivalence.functor.map ((π).map f))) =
      (πC).map (basepointAdjunction.homEquiv A Y f) := by
  change pointHomTransport A Y (ordinaryPoint cofibrantReplacement fibrantReplacement
    selfHomClassCompatibility ((π).map f)) = _
  rw [ordinaryPoint_map f]
  exact pointHomTransport_map A f

/-- The transport of the image under the iterated/horn equivalence of a projected original
map. -/
example {Y : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj A ⟶ Y) :
    hornPointHomTransport A Y (@ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility) _ _
        (hornUnderlyingEquivalence.functor.map ((π).map f))) =
      (πC).map (basepointAdjunction.homEquiv A Y f) := by
  change hornPointHomTransport A Y (ordinaryPoint iteratedCofibrantReplacement
    hornFibrantReplacement selfHomClassCompatibility ((π).map f)) = _
  rw [hornOrdinaryPoint_map f]
  exact hornPointHomTransport_map A f

end PointedCGWHUnderlyingHomTransportClient

end
