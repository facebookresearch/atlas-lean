/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.CartanEilenberg
public import MathlibExt.CategoryTheory.Abelian.Grothendieck.AcyclicResolution
public import MathlibExt.Algebra.Homology.CartanEilenberg.TotalAugmentation
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# The acyclic-column collapse of the Grothendieck model

Mapping a Cartan–Eilenberg resolution by a right-exact functor retains its
term-resolution augmentations. If the original terms are acyclic for this
functor, each mapped column augmentation is a quasi-isomorphism. The
first-quadrant total comparison therefore makes the mapped total
augmentation a quasi-isomorphism.

For the opposite functor of `G`, the Grothendieck condition supplies the
column acyclicity on `F(I_X)`. Taking unop gives the comparison from the
ordinary composite resolution complex to the same cohomological total
which underlies the spectral sequence.
-/

@[expose] public noncomputable section

universe uD uE vD vE uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂

namespace HomologicalComplex.CartanEilenbergResolution

variable {D : Type uD} {E : Type uE}
  [Category.{vD} D] [Category.{vE} E] [Abelian D] [Abelian E]
  [HasProjectiveResolutions D]
  {L : ChainComplex D ℕ} (P : CartanEilenbergResolution L)
  (U : D ⥤ E) [U.Additive]

/-- Mapping a singleton bicomplex commutes with its coefficient functor. -/
def mappedSingletonBicomplexIso :
    (((U.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
      (singleMapBicomplexFunctorDownNat.obj L)) ≅
        singleMapBicomplexFunctorDownNat.obj ((U.mapHomologicalComplex (.down ℕ)).obj L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j => (HomologicalComplex.singleMapHomologicalComplex U (.down ℕ) 0).app (L.X j))
    (fun i j _ =>
      ((HomologicalComplex.singleMapHomologicalComplex U (.down ℕ) 0).hom.naturality
        (L.d i j)).symm)

/-- The mapped rowwise augmentation, with its singleton target normalized. -/
def mappedFlippedAugmentation :
    ((((U.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
      P.bicomplex).flip) ⟶
        singleMapBicomplexFunctorDownNat.obj ((U.mapHomologicalComplex (.down ℕ)).obj L) :=
  ((U.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map
      P.flippedAugmentation ≫ (mappedSingletonBicomplexIso (L := L) U).hom

/-- Each original-degree component is the mapped term-resolution augmentation. -/
lemma mappedFlippedAugmentation_f (j : ℕ) :
    (mappedFlippedAugmentation P U).f j =
      ProjectiveResolution.mappedResolutionAugmentation U (P.termResolution j) := by
  simp only [mappedFlippedAugmentation, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, flippedAugmentation_f]
  rfl

/-- The mapped total augmentation retains the native symmetry of totalization. -/
def mappedTotalAugmentation :
    (((U.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
      P.bicomplex).total (.down ℕ) ⟶ (U.mapHomologicalComplex (.down ℕ)).obj L :=
  ((((U.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
      P.bicomplex).totalFlipIso (.down ℕ)).inv ≫
    totalAugmentationDownNat (mappedFlippedAugmentation P U)

variable [PreservesFiniteColimits U]

/-- Acyclic original terms give quasi-isomorphisms on every resolution column. -/
lemma mappedFlippedAugmentation_quasiIso_f
    (hU : ∀ j n : ℕ, IsZero ((U.leftDerived (n + 1)).obj (L.X j))) (j : ℕ) :
    HomologicalComplex.QuasiIso ((mappedFlippedAugmentation P U).f j) := by
  rw [mappedFlippedAugmentation_f]
  exact ProjectiveResolution.mappedResolutionAugmentation_quasiIso U
    (P.termResolution j) (hU j)

/-- The first-quadrant column comparison proves the mapped total augmentation
is a quasi-isomorphism. -/
theorem mappedTotalAugmentation_quasiIso
    (hU : ∀ j n : ℕ, IsZero ((U.leftDerived (n + 1)).obj (L.X j))) :
    HomologicalComplex.QuasiIso (mappedTotalAugmentation P U) := by
  letI : HomologicalComplex.QuasiIso
      (HomologicalComplex₂.total.map (mappedFlippedAugmentation P U) (.down ℕ)) :=
    HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant
      (mappedFlippedAugmentation P U) (mappedFlippedAugmentation_quasiIso_f P U hU)
  unfold mappedTotalAugmentation totalAugmentationDownNat
  infer_instance

end HomologicalComplex.CartanEilenbergResolution

namespace CategoryTheory.Grothendieck

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
  [PreservesFiniteLimits G]

/-- The cohomological total of the same coefficient bicomplex. -/
def cartanEilenbergTotal (X : A) : CochainComplex C ℕ :=
  ((coefficientBicomplex F G X).total (.down ℕ)).unop

/-- The standard Grothendieck condition on the original injective objects. -/
def InjectivesAreOuterAcyclic : Prop :=
  ∀ J : A, Injective J → ∀ n : ℕ,
    IsZero ((G.rightDerived (n + 1)).obj (F.obj J))

/-- The opposite left-derived column condition follows from ordinary
positive right-derived vanishing. -/
lemma oppositeInput_terms_left_acyclic (hFG : InjectivesAreOuterAcyclic F G)
    (X : A) (j n : ℕ) :
    IsZero ((G.op.leftDerived (n + 1)).obj
      ((oppositeResolutionInput F (injectiveResolution X)).X j)) := by
  let J := (injectiveResolution X).cocomplex.X j
  have hJ : Injective J := (injectiveResolution X).injective j
  have hZ : IsZero ((G.rightDerived (n + 1)).obj (F.obj J)) := hFG J hJ n
  have hZ' : IsZero ((G.op.leftDerived (n + 1)).unop.obj (F.obj J)) :=
    hZ.of_iso (G.rightDerivedOpIsoApp (n + 1) (F.obj J)).symm
  exact hZ'.op

/-- The chain augmentation before taking opposites. -/
def cartanEilenbergOppositeAugmentation (X : A) :
    (coefficientBicomplex F G X).total (.down ℕ) ⟶
      (G.op.mapHomologicalComplex (.down ℕ)).obj
        (oppositeResolutionInput F (injectiveResolution X)) :=
  (cartanEilenbergModel F X).mappedTotalAugmentation G.op

/-- Column acyclicity makes the native chain augmentation a quasi-isomorphism. -/
theorem cartanEilenbergOppositeAugmentation_quasiIso
    (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    HomologicalComplex.QuasiIso (cartanEilenbergOppositeAugmentation F G X) :=
  (cartanEilenbergModel F X).mappedTotalAugmentation_quasiIso G.op
    (oppositeInput_terms_left_acyclic F G hFG X)

/-- The comparison from `G(F(I_X))` to the cohomological total. -/
def cartanEilenbergResolutionComparison (X : A) :
    (G.mapHomologicalComplex (.up ℕ)).obj (resolutionInput F (injectiveResolution X)) ⟶
      cartanEilenbergTotal F G X :=
  (HomologicalComplex.unopFunctor C (.down ℕ)).map
    (cartanEilenbergOppositeAugmentation F G X).op

/-- The comparison is a quasi-isomorphism under the same Grothendieck hypothesis. -/
theorem cartanEilenbergResolutionComparison_quasiIso
    (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    HomologicalComplex.QuasiIso (cartanEilenbergResolutionComparison F G X) :=
  (HomologicalComplex.quasiIso_unopFunctor_map_iff _).2
    (cartanEilenbergOppositeAugmentation_quasiIso F G hFG X)

/-- The cohomology of the spectral-sequence total identifies with the
ordinary right-derived functor of the composite. -/
def cartanEilenbergAbutmentIso (hFG : InjectivesAreOuterAcyclic F G) (X : A) (n : ℕ) :
    (cartanEilenbergTotal F G X).homology n ≅ ((F ⋙ G).rightDerived n).obj X := by
  letI := cartanEilenbergResolutionComparison_quasiIso F G hFG X
  exact (HomologicalComplex.isoOfQuasiIsoAt
      (cartanEilenbergResolutionComparison F G X) n).symm ≪≫
    (HomologicalComplex.homologyFunctor C (.up ℕ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℕ)).app
        (injectiveResolution X).cocomplex).symm ≪≫
    ((injectiveResolution X).isoRightDerivedObj (F ⋙ G) n).symm

end CategoryTheory.Grothendieck
