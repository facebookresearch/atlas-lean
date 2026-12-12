/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
public import MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# Derived adjunctions for modules over the continuous coefficient ring

For a morphism of schemes $f$ whose inverse image (the left adjoint of direct image) exists and
is exact, with enough injectives (`ModuleInjectives`), this module constructs
`WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted.imageDerivedAdjunction`: an
adjunction between derived inverse image and derived direct image along $f$ whose unit, on every
bounded-below complex, is the expected unit `normalizedImageUnit` (the underived unit applied
degreewise, followed by the units of the derived functors) (`ImageDerivedAdjunction`). For an
open immersion $j$ along which restriction and extension by zero (its left adjoint) exist and are
exact, it likewise constructs
`WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted.openDerivedAdjunction`: an
adjunction between derived extension by zero and derived restriction along $j$ whose unit is
`normalizedExtensionUnit` (`OpenDerivedAdjunction`). For sheaves of modules over a commutative
ring $R$ and a morphism of schemes $f$, it constructs
`WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted.derivedAdjunction`: the adjunction
$Lf^* ⊣ Rf_*$ whose unit is `AdicDerivedContracts.normalizedDerivedUnit`
(`AdicDerivedContracts.DerivedAdjunction`). All three keep the full names of the wanted statements
they prove. The deprecated alias
`WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted.globalSectionsPushforward` moves here
unchanged from the wanted module it lived in, which no wanted statement needs any longer.

The adjunctions are Mathlib's derived adjunction `Adjunction.derived'` for the degreewise
adjunction on bounded-below cochain complexes. Since the left adjoint is exact, its derived unit is
an isomorphism, so its derived functor is also a left derived functor of the degreewise functor;
the composite of the two derived functors is a right derived functor by the injective derivability
structure (`LocalizerMorphism.Derives.isRightDerivedFunctor_of_isIso`). The unit is then read off
`Adjunction.derivedη_fac_app`. These steps are stated for any adjunction between abelian
categories whose left adjoint preserves finite limits, as private declarations of this module.

References (moved verbatim from the deleted `AdicDerivedComparisonsWanted` module):

References: Stacks Project, Tag 07A6 (the derived adjunction for ringed topoi);
Bhatt–Scholze, *The pro-étale topology for schemes*, §5.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AdicDerivedAdjunctions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open AdicRingedSiteOperations AdicDerivedCompactSupports

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {G : C ⥤ D} {F : D ⥤ C} (adj : G ⊣ F) [G.Additive] [F.Additive]

/-- The adjunction induced degreewise on bounded-below cochain complexes. -/
private def cochainAdjunction : G.mapCochainComplexPlus ⊣ F.mapCochainComplexPlus :=
  Adjunction.mkOfUnitCounit
  { unit :=
      { app K := ObjectProperty.homMk ((adj.unit.mapHomologicalComplex (.up ℤ)).app K.obj)
        naturality K L a := by
          apply ObjectProperty.hom_ext
          exact (adj.unit.mapHomologicalComplex (.up ℤ)).naturality a.hom }
    counit :=
      { app K := ObjectProperty.homMk ((adj.counit.mapHomologicalComplex (.up ℤ)).app K.obj)
        naturality K L a := by
          apply ObjectProperty.hom_ext
          exact (adj.counit.mapHomologicalComplex (.up ℤ)).naturality a.hom }
    left_triangle := by
      ext K : 2
      apply ObjectProperty.hom_ext
      ext n
      simp
    right_triangle := by
      ext K : 2
      apply ObjectProperty.hom_ext
      ext n
      simp }

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

omit [F.Additive] in
include adj in
/-- An exact left adjoint has an invertible derived unit. -/
private theorem isIso_rightDerivedFunctorPlusUnit [PreservesFiniteLimits G] :
    IsIso G.rightDerivedFunctorPlusUnit := by
  have : PreservesFiniteColimits G := by
    let := adj.isLeftAdjoint
    infer_instance
  have hF : (CochainComplex.Plus.quasiIso C).IsInvertedBy
      (G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
    intro K L φ hφ
    rw [CochainComplex.Plus.quasiIso_iff] at hφ
    refine Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ ?_
    rw [CochainComplex.Plus.quasiIso_iff]
    change QuasiIso ((G.mapHomologicalComplex _).map φ.hom)
    infer_instance
  exact Functor.isIso_of_isRightDerivedFunctor_of_inverts _ G.rightDerivedFunctorPlusUnit hF

variable [EnoughInjectives D]

omit [F.Additive] [EnoughInjectives D] in
/-- With an invertible derived unit, the derived functor is also a left derived functor. -/
private theorem isLeftDerivedFunctor_rightDerivedFunctorPlus
    [IsIso G.rightDerivedFunctorPlusUnit] :
    G.rightDerivedFunctorPlus.IsLeftDerivedFunctor (inv G.rightDerivedFunctorPlusUnit)
      (CochainComplex.Plus.quasiIso C) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ (asIso (inv G.rightDerivedFunctorPlusUnit))

/-- With an invertible derived unit of the left functor, the composite of the derived functors is
a left derived functor. -/
private theorem isLeftDerivedFunctor_rightDerivedFunctorPlus_comp
    [IsIso G.rightDerivedFunctorPlusUnit] :
    (G.rightDerivedFunctorPlus ⋙ F.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (inv G.rightDerivedFunctorPlusUnit) F.rightDerivedFunctorPlus)
      (CochainComplex.Plus.quasiIso C) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ (asIso _)

/-- The composite of the derived functors in the other order is a right derived functor, by the
injective derivability structure. -/
private theorem isRightDerivedFunctor_rightDerivedFunctorPlus_comp :
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (Functor.whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫
        (Functor.associator _ _ _).hom) (CochainComplex.Plus.quasiIso D) := by
  refine LocalizerMorphism.Derives.isRightDerivedFunctor_of_isIso
    (Φ := CochainComplex.Plus.localizerMorphism D) ?_ _ ?_
  · intro K L f hf
    have := CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F f hf
    dsimp at this ⊢
    infer_instance
  · intro K
    dsimp
    infer_instance

variable [PreservesFiniteLimits G]

/-- For an adjunction whose left adjoint preserves finite limits: the adjunction between the
derived functors on bounded-below derived categories. -/
private def derivedAdjunction : G.rightDerivedFunctorPlus ⊣ F.rightDerivedFunctorPlus :=
  haveI := isIso_rightDerivedFunctorPlusUnit adj
  haveI := isLeftDerivedFunctor_rightDerivedFunctorPlus (G := G)
  haveI := isLeftDerivedFunctor_rightDerivedFunctorPlus_comp (G := G) (F := F)
  haveI := isRightDerivedFunctor_rightDerivedFunctorPlus_comp (G := G) (F := F)
  (cochainAdjunction adj).derived (CochainComplex.Plus.quasiIso C)
    (CochainComplex.Plus.quasiIso D) (inv G.rightDerivedFunctorPlusUnit)
    F.rightDerivedFunctorPlusUnit

/-- The unit of `derivedAdjunction` on a complex: the degreewise unit, followed by the units of
the derived functors. -/
private theorem derivedAdjunction_unit_app (K : CochainComplex.Plus C) :
    (derivedAdjunction adj).unit.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((cochainAdjunction adj).unit.app K) ≫
        F.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnit.app K) := by
  have := isIso_rightDerivedFunctorPlusUnit adj
  have := isLeftDerivedFunctor_rightDerivedFunctorPlus_comp (G := G) (F := F)
  have h := Adjunction.derivedη_fac_app (cochainAdjunction adj) (CochainComplex.Plus.quasiIso C)
    (inv G.rightDerivedFunctorPlusUnit) F.rightDerivedFunctorPlusUnit K
  rw [derivedAdjunction, Adjunction.derived_unit]
  rw [← Category.assoc, ← h, Category.assoc, ← Functor.map_comp]
  simp

end General

attribute [local instance] HasDerivedCategory.standard

/-- The derived adjunction between inverse and direct image. -/
@[instance_reducible, no_expose]
def _root_.WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted.imageDerivedAdjunction
    (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X Y : Scheme} (f : X ⟶ Y) [(pushforward E f).IsRightAdjoint]
    [PreservesFiniteLimits (pullback E f)] [ModuleInjectives E] :
    ImageDerivedAdjunction E f where
  adjunction := derivedAdjunction (pullbackPushforwardAdjunction E f)
  unit_normalization K := derivedAdjunction_unit_app (pullbackPushforwardAdjunction E f) K

/-- The derived adjunction for extension by zero along an open immersion. -/
@[instance_reducible, no_expose]
def _root_.WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted.openDerivedAdjunction
    (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j]
    [(pushforward E j).IsRightAdjoint] [(pullback E j).IsRightAdjoint] [ModuleInjectives E]
    [PreservesFiniteLimits (extensionByZero E j)] [PreservesFiniteLimits (pullback E j)] :
    OpenDerivedAdjunction E j where
  adjunction := derivedAdjunction (extensionAdjunction E j)
  unit_normalization K := derivedAdjunction_unit_app (extensionAdjunction E j) K

/-- The adjunction `Lf^* ⊣ Rf_*` with the expected unit. -/
@[instance_reducible, no_expose]
def _root_.WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted.derivedAdjunction (R : Type)
    [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) : AdicDerivedContracts.DerivedAdjunction R f where
  adjunction := MathlibExt.AlgebraicGeometry.AdicDerivedAdjunctions.derivedAdjunction
    (ProEtaleCohomologyFunctoriality.pullbackAdjunction R f)
  unit_normalization K :=
    MathlibExt.AlgebraicGeometry.AdicDerivedAdjunctions.derivedAdjunction_unit_app
      (ProEtaleCohomologyFunctoriality.pullbackAdjunction R f) K

@[deprecated MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage.globalSectionsPushforward
  (since := "2026-12-03")]
alias _root_.WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted.globalSectionsPushforward :=
  MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage.globalSectionsPushforward

end MathlibExt.AlgebraicGeometry.AdicDerivedAdjunctions
