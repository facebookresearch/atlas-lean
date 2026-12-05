/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingHomTransport
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedAdjunctionCoherence

/-!
# Transport of points along the derived free pointed space adjunction

The free pointed space Quillen adjunction `Under.costar CGWH.point ⊣ Under.forget CGWH.point`
has a chosen derived adjunction between the full localizations of CGWH spaces and of pointed
CGWH spaces, built from the generated replacements of both model categories. Its Hom bijection,
composed with the identification of pointed homotopy maps with points of the derived
self-enriched Hom, transports points of the derived self-enriched Hom out of a derived free
pointed space to maps into the derived underlying space, for arbitrary objects of both
localizations.

The transport is natural in the pointed target and in the unpointed source; the source square
uses the contravariant action of the derived self-enriched Hom, obtained from the `S⁰`-Hom
equivalence and the derived based mapping object. The enriched unit is sent to the derived unit,
the derived counit corresponds to its point, and on an original pointed map the point
`π(curry' f) ≫ (original map)`, read through the left comparison, is sent to the projected
original adjunct followed by the right comparison. The same holds for the iterated/horn
derived self-enrichment, and the two transports agree through the enriched comparison.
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

/-- The generated replacements of CGWH spaces. -/
abbrev cgwhGeneratedData : GeneratedFunctorialReplacements.Data (C := CGWH.{u, v}) :=
  GeneratedFunctorialReplacements.replacementsOfFactors
    CGWH.cofibrantGenerationData.{u, v}.cofibrantFactorizationData
    CGWH.cofibrantGenerationData.{u, v}.fibrantFactorizationData

/-- The generated replacements of pointed CGWH spaces. -/
abbrev pointedGeneratedData : GeneratedFunctorialReplacements.Data (C := PointedCGWH.{u, v}) :=
  GeneratedFunctorialReplacements.replacementsOfFactors cofibrantFactorizationData
    fibrantFactorizationData

/-- The derived free pointed space functor. -/
abbrev derivedBasepoint : HoC ⥤ Ho :=
  DerivedFunctorCoherence.left basepointAdjunction.{u, v} cgwhGeneratedData

/-- The derived underlying space functor. -/
abbrev derivedUnderlyingSpace : Ho ⥤ HoC :=
  DerivedFunctorCoherence.right basepointAdjunction.{u, v} pointedGeneratedData

/-- The chosen derived free pointed space adjunction. -/
abbrev derivedBasepointAdjunction : derivedBasepoint.{u, v} ⊣ derivedUnderlyingSpace :=
  DerivedAdjunctionCoherence.chosenAdjunction basepointAdjunction cgwhGeneratedData
    pointedGeneratedData

/-- The actual derived self-enriched Hom. -/
abbrev derivedSelfHom : (Ho)ᵒᵖ ⥤ Ho ⥤ Ho :=
  derived (V := PointedCGWH.{u, v}) cofibrantReplacement fibrantReplacement
    selfHomClassCompatibility

/-- The iterated/horn derived self-enriched Hom. -/
abbrev hornDerivedSelfHom : (Ho)ᵒᵖ ⥤ Ho ⥤ Ho :=
  derived (V := PointedCGWH.{u, v}) iteratedCofibrantReplacement hornFibrantReplacement
    selfHomClassCompatibility

/-- The `S⁰`-Hom equivalence is natural in the source. -/
theorem sphereZeroHomEquiv_naturality_source {A A' : Ho} (a : A ⟶ A') (Z : Ho) (f : A' ⟶ Z) :
    sphereZeroHomEquiv cofibrantReplacement.{u, v} fibrantReplacement A Z (a ≫ f) =
      sphereZeroHomEquiv cofibrantReplacement fibrantReplacement A' Z f ≫
        ((derivedInternalHom cofibrantReplacement fibrantReplacement).map a.op).app Z := by
  rw [sphereZeroHomEquiv_apply, sphereZeroHomEquiv_apply,
    ← DerivedTensorSourceAdjunction.homEquiv_naturality_parameter]
  congr 1
  have h := (derivedRightUnitor cofibrantReplacement.{u, v}).hom.naturality a
  dsimp at h ⊢
  rw [← Category.assoc, ← Category.assoc, h]

/-- The actual ordinary point of a precomposite is the point followed by the contravariant
action of the derived self-enriched Hom. -/
theorem ordinaryPointEquiv_precomp {X X' Z : Ho} (a : X' ⟶ X) (h : X ⟶ Z) :
    ordinaryPointEquiv X' Z (a ≫ h) =
      ordinaryPointEquiv X Z h ≫ (derivedSelfHom.{u, v}.map a.op).app Z := by
  rw [ordinaryPointEquiv_apply, ordinaryPointEquiv_apply, ordinaryPoint_eq_sphereZeroHomEquiv,
    ordinaryPoint_eq_sphereZeroHomEquiv, sphereZeroHomEquiv_naturality_source, Category.assoc,
    Category.assoc]
  congr 1
  exact NatTrans.congr_app
    ((derivedHomTransport cofibrantReplacement fibrantReplacement).hom.naturality a.op) Z

/-- Points of the actual derived self-enriched Hom out of the derived free pointed space are maps
into the derived underlying space. -/
def localizedPointHomTransport (X : HoC) (Y : Ho) :
    (𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) ≃
      (X ⟶ derivedUnderlyingSpace.obj Y) :=
  (ordinaryPointEquiv _ _).symm.trans (derivedBasepointAdjunction.homEquiv X Y)

/-- Points of the iterated/horn derived self-enriched Hom out of the derived free pointed space
are maps into the derived underlying space. -/
def hornLocalizedPointHomTransport (X : HoC) (Y : Ho) :
    (𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) ≃
      (X ⟶ derivedUnderlyingSpace.obj Y) :=
  (hornOrdinaryPointEquiv _ _).symm.trans (derivedBasepointAdjunction.homEquiv X Y)

theorem localizedPointHomTransport_apply (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    localizedPointHomTransport X Y p =
      derivedBasepointAdjunction.homEquiv X Y ((ordinaryPointEquiv _ _).symm p) :=
  rfl

/-- The transport is natural in the pointed target. -/
theorem localizedPointHomTransport_naturality_target (X : HoC) {Y Y' : Ho} (g : Y ⟶ Y')
    (p : 𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    localizedPointHomTransport X Y' (p ≫ (derivedSelfHom.obj (op _)).map g) =
      localizedPointHomTransport X Y p ≫ derivedUnderlyingSpace.map g := by
  rw [localizedPointHomTransport_apply, localizedPointHomTransport_apply,
    ← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [Equiv.symm_apply_eq, ordinaryPointEquiv_comp, Equiv.apply_symm_apply]

/-- The transport is natural in the unpointed source. -/
theorem localizedPointHomTransport_naturality_source {X X' : HoC} (a : X' ⟶ X) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    localizedPointHomTransport X' Y (p ≫ (derivedSelfHom.map (derivedBasepoint.map a).op).app Y) =
      a ≫ localizedPointHomTransport X Y p := by
  rw [localizedPointHomTransport_apply, localizedPointHomTransport_apply,
    ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Equiv.symm_apply_eq, ordinaryPointEquiv_precomp, Equiv.apply_symm_apply]

/-- The enriched unit of the derived free pointed space is sent to the derived unit. -/
theorem localizedPointHomTransport_eId (X : HoC) :
    localizedPointHomTransport X (derivedBasepoint.obj X)
        (@eId (Ho) _ _ (Ho)
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
          (derivedBasepoint.obj X)) =
      derivedBasepointAdjunction.{u, v}.unit.app X := by
  rw [localizedPointHomTransport_apply, ← Adjunction.homEquiv_id]
  congr 1
  rw [Equiv.symm_apply_eq, ordinaryPointEquiv_apply, ordinaryPoint_id]

/-- The derived counit corresponds to the identity of the derived underlying space. -/
theorem localizedPointHomTransport_counit (Y : Ho) :
    localizedPointHomTransport (derivedUnderlyingSpace.obj Y) Y
        (ordinaryPointEquiv _ _ (derivedBasepointAdjunction.{u, v}.counit.app Y)) =
      𝟙 (derivedUnderlyingSpace.obj Y) := by
  rw [localizedPointHomTransport_apply, Equiv.symm_apply_apply, Adjunction.homEquiv_unit]
  exact derivedBasepointAdjunction.right_triangle_components Y

/-- On original objects, the derived unit read through the left comparison is the projected
original unit followed by the right comparison. -/
theorem localizedPointHomTransport_eId_original (X₀ : CGWH.{u, v}) :
    localizedPointHomTransport ((πC).obj X₀) (derivedBasepoint.obj ((πC).obj X₀))
          (@eId (Ho) _ _ (Ho)
            (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
            (derivedBasepoint.obj ((πC).obj X₀))) ≫
        derivedUnderlyingSpace.map
          ((DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app X₀) =
      (πC).map (basepointAdjunction.unit.app X₀) ≫
        (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app
          ((Under.costar CGWH.point).obj X₀) := by
  rw [localizedPointHomTransport_eId]
  exact DerivedAdjunctionCoherence.unit_fac basepointAdjunction cgwhGeneratedData
    pointedGeneratedData X₀

/-- On an original pointed map, the point `π(curry' f) ≫ (original map)`, read through the left
comparison, is sent to the projected original adjunct followed by the right comparison. -/
theorem localizedPointHomTransport_original {X₀ : CGWH.{u, v}} {Y₀ : PointedCGWH.{u, v}}
    (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) :
    localizedPointHomTransport ((πC).obj X₀) ((π).obj Y₀)
        (((π).map (MonoidalClosed.curry' f) ≫
          ((originalToDerived cofibrantReplacement fibrantReplacement
            selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
          (derivedSelfHom.map ((DerivedFunctorCoherence.leftComparison basepointAdjunction
            cgwhGeneratedData).app X₀).op).app ((π).obj Y₀)) =
      (πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫
        (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app
          Y₀ := by
  rw [← ordinaryPoint_map f, ← ordinaryPointEquiv_apply, ← ordinaryPointEquiv_precomp,
    localizedPointHomTransport_apply]
  refine (congrArg (derivedBasepointAdjunction.homEquiv _ _) (Equiv.symm_apply_apply _ _)).trans ?_
  exact DerivedAdjunctionCoherence.homEquiv_source_map basepointAdjunction cgwhGeneratedData
    pointedGeneratedData X₀ Y₀ f

/-- The two transports agree through the enriched comparison. -/
theorem hornLocalizedPointHomTransport_choice (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    hornLocalizedPointHomTransport X Y (p ≫ hornChoiceMap _ _) =
      localizedPointHomTransport X Y p := by
  change derivedBasepointAdjunction.homEquiv X Y
      ((hornOrdinaryPointEquiv _ _).symm (p ≫ hornChoiceMap _ _)) =
    derivedBasepointAdjunction.homEquiv X Y ((ordinaryPointEquiv _ _).symm p)
  congr 1
  rw [Equiv.symm_apply_eq, ← ordinaryPointEquiv_comp_choice, Equiv.apply_symm_apply]

/-- The two transports agree through the exact inverse enriched comparison. -/
theorem localizedPointHomTransport_inverse (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    localizedPointHomTransport X Y (p ≫ hornChoiceInverseMap _ _) =
      hornLocalizedPointHomTransport X Y p := by
  change derivedBasepointAdjunction.homEquiv X Y
      ((ordinaryPointEquiv _ _).symm (p ≫ hornChoiceInverseMap _ _)) =
    derivedBasepointAdjunction.homEquiv X Y ((hornOrdinaryPointEquiv _ _).symm p)
  congr 1
  rw [Equiv.symm_apply_eq, ← hornOrdinaryPointEquiv_comp_inverse, Equiv.apply_symm_apply]

end PointedCGWH
