/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHLocalizedHomTransport

/-!
# The free pointed space adjunction on the underlying categories of the derived self-enrichments

The chosen derived free pointed space adjunction between the localizations of CGWH spaces and of
pointed CGWH spaces, composed with the equivalence of the pointed homotopy category with the
underlying ordinary category of a native derived self-enrichment, is an ordinary adjunction
between the localization of CGWH spaces and that underlying category. This is done for the
actual and for the iterated/horn derived self-enrichments. No enriched adjunction is asserted:
the localization of CGWH spaces carries no enrichment here.

The Hom bijection of each composite adjunction is the corresponding transport of points along
the derived free pointed space adjunction. Its unit is the derived unit, and its counit is the
point of the derived counit. On an original pointed map, the point `π(curry' f) ≫ (original
map)` read through the left comparison is sent to the projected original adjunct followed by
the right comparison. The two left adjoints are related through the underlying enriched
comparison, and so are the two Hom bijections on points.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The underlying category of the actual derived self-enrichment. -/
abbrev ActualUnderlying : Type _ :=
  DerivedUnderlying cofibrantReplacement.{u, v} fibrantReplacement

/-- The underlying category of the iterated/horn derived self-enrichment. -/
abbrev HornUnderlying : Type _ :=
  DerivedUnderlying iteratedCofibrantReplacement.{u, v} hornFibrantReplacement

/-- The derived free pointed space into the actual underlying category. -/
abbrev underlyingBasepoint : HoC ⥤ ActualUnderlying.{u, v} :=
  derivedBasepoint ⋙ underlyingEquivalence.functor

/-- The derived underlying space out of the actual underlying category. -/
abbrev underlyingUnderlyingSpace : ActualUnderlying.{u, v} ⥤ HoC :=
  underlyingEquivalence.inverse ⋙ derivedUnderlyingSpace

/-- The derived free pointed space into the iterated/horn underlying category. -/
abbrev hornUnderlyingBasepoint : HoC ⥤ HornUnderlying.{u, v} :=
  derivedBasepoint ⋙ hornUnderlyingEquivalence.functor

/-- The derived underlying space out of the iterated/horn underlying category. -/
abbrev hornUnderlyingUnderlyingSpace : HornUnderlying.{u, v} ⥤ HoC :=
  hornUnderlyingEquivalence.inverse ⋙ derivedUnderlyingSpace

/-- The free pointed space adjunction on the actual underlying category. -/
def underlyingBasepointAdjunction :
    underlyingBasepoint.{u, v} ⊣ underlyingUnderlyingSpace :=
  derivedBasepointAdjunction.comp underlyingEquivalence.toAdjunction

/-- The free pointed space adjunction on the iterated/horn underlying category. -/
def hornUnderlyingBasepointAdjunction :
    hornUnderlyingBasepoint.{u, v} ⊣ hornUnderlyingUnderlyingSpace :=
  derivedBasepointAdjunction.comp hornUnderlyingEquivalence.toAdjunction

/-- The Hom bijection of the actual adjunction is the transport of points. -/
theorem underlyingBasepointAdjunction_homEquiv (X : HoC) (Y : ActualUnderlying.{u, v})
    (g : underlyingBasepoint.obj X ⟶ Y) :
    underlyingBasepointAdjunction.homEquiv X Y g =
      localizedPointHomTransport X Y (@ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ Y g) := by
  rw [underlyingBasepointAdjunction, Adjunction.comp_homEquiv, Equiv.trans_apply]
  exact congrArg (derivedBasepointAdjunction.homEquiv X _)
    ((Adjunction.homEquiv_unit _ _ _ _).trans (Category.id_comp _))

/-- The two descriptions of the iterated/horn point bijection have the same inverse. -/
theorem hornPointEquiv_symm_eq (X Y : Ho)
    (x : 𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{u, v}.obj (op X)).obj Y) :
    (pointEquivOfBijective iteratedCofibrantReplacement hornFibrantReplacement
      hornOrdinaryPoint_bijective X Y).symm x = (hornOrdinaryPointEquiv X Y).symm x := by
  rw [Equiv.symm_apply_eq]
  exact ((hornOrdinaryPointEquiv X Y).apply_symm_apply x).symm.trans
    (hornOrdinaryPointEquiv_apply _)

/-- The Hom bijection of the iterated/horn adjunction is the iterated/horn transport of
points. -/
theorem hornUnderlyingBasepointAdjunction_homEquiv (X : HoC) (Y : HornUnderlying.{u, v})
    (g : hornUnderlyingBasepoint.obj X ⟶ Y) :
    hornUnderlyingBasepointAdjunction.homEquiv X Y g =
      hornLocalizedPointHomTransport X Y (@ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility) _ Y g) := by
  rw [hornUnderlyingBasepointAdjunction, Adjunction.comp_homEquiv, Equiv.trans_apply]
  exact congrArg (derivedBasepointAdjunction.homEquiv X _)
    (((Adjunction.homEquiv_unit _ _ _ _).trans (Category.id_comp _)).trans
      (hornPointEquiv_symm_eq _ _ _))

/-- The unit of the actual adjunction is the derived unit. -/
theorem underlyingBasepointAdjunction_unit_app (X : HoC) :
    underlyingBasepointAdjunction.{u, v}.unit.app X = derivedBasepointAdjunction.unit.app X := by
  rw [underlyingBasepointAdjunction, Adjunction.comp_unit_app]
  exact (congrArg (derivedBasepointAdjunction.unit.app X ≫ ·)
    (derivedUnderlyingSpace.map_id _)).trans (Category.comp_id _)

/-- The unit of the iterated/horn adjunction is the derived unit. -/
theorem hornUnderlyingBasepointAdjunction_unit_app (X : HoC) :
    hornUnderlyingBasepointAdjunction.{u, v}.unit.app X =
      derivedBasepointAdjunction.unit.app X := by
  rw [hornUnderlyingBasepointAdjunction, Adjunction.comp_unit_app]
  exact (congrArg (derivedBasepointAdjunction.unit.app X ≫ ·)
    (derivedUnderlyingSpace.map_id _)).trans (Category.comp_id _)

/-- The counit of the actual adjunction is the point of the derived counit. -/
theorem underlyingBasepointAdjunction_counit_app (Y : ActualUnderlying.{u, v}) :
    @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ Y
        (underlyingBasepointAdjunction.counit.app Y) =
      ordinaryPointEquiv _ _ (derivedBasepointAdjunction.counit.app Y) := by
  rw [underlyingBasepointAdjunction, Adjunction.comp_counit_app, Equivalence.toAdjunction_counit]
  exact congrArg _ (Category.comp_id _)

/-- The counit of the iterated/horn adjunction is the iterated/horn point of the derived
counit. -/
theorem hornUnderlyingBasepointAdjunction_counit_app (Y : HornUnderlying.{u, v}) :
    @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility) _ Y
        (hornUnderlyingBasepointAdjunction.counit.app Y) =
      hornOrdinaryPointEquiv _ _ (derivedBasepointAdjunction.counit.app Y) := by
  rw [hornUnderlyingBasepointAdjunction, Adjunction.comp_counit_app,
    Equivalence.toAdjunction_counit, hornOrdinaryPointEquiv_apply]
  exact congrArg _ (Category.comp_id _)

/-- On an original pointed map, the actual adjunction sends the point `π(curry' f) ≫ (original
map)`, read through the left comparison, to the projected original adjunct followed by the right
comparison. -/
theorem underlyingBasepointAdjunction_original {X₀ : CGWH.{u, v}} {Y₀ : PointedCGWH.{u, v}}
    (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) :
    underlyingBasepointAdjunction.homEquiv ((πC).obj X₀) ((π).obj Y₀)
        (@ForgetEnrichment.homOf (Ho) (Ho) _ _
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ _
          (((π).map (MonoidalClosed.curry' f) ≫
            ((originalToDerived cofibrantReplacement fibrantReplacement
              selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
            (derivedSelfHom.map ((DerivedFunctorCoherence.leftComparison basepointAdjunction
              cgwhGeneratedData).app X₀).op).app ((π).obj Y₀))) =
      (πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫
        (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app
          Y₀ :=
  (underlyingBasepointAdjunction_homEquiv _ _ _).trans (localizedPointHomTransport_original f)

/-- The iterated/horn left adjoint is the actual left adjoint followed by the underlying enriched
comparison. -/
def hornUnderlyingBasepointIso :
    hornUnderlyingBasepoint.{u, v} ≅
      underlyingBasepoint ⋙ hornUnderlyingCategoryEquivalence.functor :=
  Functor.isoWhiskerLeft derivedBasepoint hornUnderlyingEquivalence_functorIso ≪≫
    (Functor.associator _ _ _).symm

/-- The iterated/horn right adjoint is the underlying inverse enriched comparison followed by
the actual right adjoint. -/
def hornUnderlyingUnderlyingSpaceIso :
    hornUnderlyingCategoryEquivalence.{u, v}.inverse ⋙ underlyingUnderlyingSpace ≅
      hornUnderlyingUnderlyingSpace :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight hornUnderlyingEquivalence_inverseIso derivedUnderlyingSpace

end PointedCGWH
