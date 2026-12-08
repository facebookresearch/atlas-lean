/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.EdgeNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.StartingPage

/-!
# Grothendieck sequences from supplied resolutions

A model consists of an actual injective resolution and an actual
nonnegative Cartan–Eilenberg resolution of its mapped opposite complex.
The bicomplex, native spectral sequence, second-page coordinates and
acyclic-column comparison are constructed from these two resolutions.
No page or abutment comparison is part of the supplied data.

The ring-free construction retains independent object and morphism
universes for all three abelian categories.
-/

@[expose] public noncomputable section

universe uC uD uE vC vD vE

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂
open CategoryTheory.ComposableArrows

namespace CategoryTheory.Grothendieck

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- An injective resolution and a Cartan–Eilenberg resolution of its actual mapped complex. -/
structure SuppliedModel (X : C) where
  /-- The injective resolution of the coefficient object. -/
  I : InjectiveResolution X
  /-- The nonnegative Cartan–Eilenberg resolution in the opposite coefficient category. -/
  P : HomologicalComplex.CartanEilenbergResolution (oppositeResolutionInput F I)

namespace SuppliedModel

variable {F} {X : C} (M : SuppliedModel F X)

/-- The same coefficient functor acts in both directions of the supplied bicomplex. -/
def bicomplex : HomologicalComplex₂ Eᵒᵖ (.down ℕ) (.down ℕ) :=
  ((G.op.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj M.P.bicomplex

/-- The native homological spectral sequence of the actual first-quadrant bicomplex. -/
def homologicalSequence : SpectralSequence Eᵒᵖ
    (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 1 :=
  (M.bicomplex G).partialTotalSpectralObject.spectralSequence
    CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The ordinary Grothendieck sequence starts at the actual second page. -/
def sequence : SpectralSequence E
    (fun r => (ComplexShape.spectralSequenceNat (-r, r - 1)).symm) 2 :=
  SpectralSequence.fromPage (SpectralSequence.unopSequence (M.homologicalSequence G)) 2 (by decide)

/-- The total is the unop of the same native totalization. -/
def total : CochainComplex E ℕ := ((M.bicomplex G).total (.down ℕ)).unop

/-- The opposite second page is computed by the actual row-homology resolution. -/
def secondPageOppIso (p q : ℕ) :
    ((M.homologicalSequence G).page 2).X (p, q) ≅
      (G.op.leftDerived p).obj (op ((F.rightDerived q).obj X)) :=
  (M.bicomplex G).partialTotalSecondPageVerticalHomologyIso p q ≪≫
    HomologicalComplex.homologyMapIso
      (verticalHomologyComplexMapFunctorIso M.P.bicomplex q M.P.rowComplexSplitting G.op) p ≪≫
    ((M.P.cartanEilenbergVerticalHomologyResolution q).isoLeftDerivedObj G.op p).symm ≪≫
    (G.op.leftDerived p).mapIso (oppositeInputHomologyIso F M.I q)

/-- The second page has its ordinary iterated right-derived coordinate. -/
def secondPageIso (p q : ℕ) :
    ((M.sequence G).page 2).X (p, q) ≅ (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  (M.secondPageOppIso G p q).unop.symm ≪≫
    (G.rightDerivedOpIsoApp p ((F.rightDerived q).obj X)).symm

/-- The chain augmentation is the mapped native Cartan–Eilenberg total augmentation. -/
def oppositeAugmentation : (M.bicomplex G).total (.down ℕ) ⟶
    (G.op.mapHomologicalComplex (.down ℕ)).obj (oppositeResolutionInput F M.I) :=
  M.P.mappedTotalAugmentation G.op

/-- The comparison uses the actual composite-resolution complex. -/
def resolutionComparison :
    (G.mapHomologicalComplex (.up ℕ)).obj (resolutionInput F M.I) ⟶ M.total G :=
  (HomologicalComplex.unopFunctor E (.down ℕ)).map (M.oppositeAugmentation G).op

variable [PreservesFiniteLimits G]

/-- The usual Grothendieck hypothesis supplies acyclicity on every term of any supplied resolution. -/
lemma input_terms_left_acyclic (hFG : InjectivesAreOuterAcyclic F G) (j n : ℕ) :
    IsZero ((G.op.leftDerived (n + 1)).obj ((oppositeResolutionInput F M.I).X j)) := by
  have hz := hFG (M.I.cocomplex.X j) (M.I.injective j) n
  have hz' : IsZero ((G.op.leftDerived (n + 1)).unop.obj (F.obj (M.I.cocomplex.X j))) :=
    hz.of_iso (G.rightDerivedOpIsoApp (n + 1) (F.obj (M.I.cocomplex.X j))).symm
  exact hz'.op

/-- Acyclic columns make the same supplied total augmentation a quasi-isomorphism. -/
lemma oppositeAugmentation_quasiIso (hFG : InjectivesAreOuterAcyclic F G) :
    HomologicalComplex.QuasiIso (M.oppositeAugmentation G) :=
  M.P.mappedTotalAugmentation_quasiIso G.op (M.input_terms_left_acyclic G hFG)

/-- The cohomological resolution comparison is a quasi-isomorphism under the standard hypothesis. -/
lemma resolutionComparison_quasiIso (hFG : InjectivesAreOuterAcyclic F G) :
    HomologicalComplex.QuasiIso (M.resolutionComparison G) :=
  (HomologicalComplex.quasiIso_unopFunctor_map_iff _).2 (M.oppositeAugmentation_quasiIso G hFG)

/-- The abutment is ordinary composite derivation, computed from the supplied injective resolution. -/
def abutmentIso (hFG : InjectivesAreOuterAcyclic F G) (n : ℕ) :
    (M.total G).homology n ≅ ((F ⋙ G).rightDerived n).obj X := by
  letI := M.resolutionComparison_quasiIso G hFG
  exact (HomologicalComplex.isoOfQuasiIsoAt (M.resolutionComparison G) n).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℕ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℕ)).app M.I.cocomplex).symm ≪≫
    (M.I.isoRightDerivedObj (F ⋙ G) n).symm

/-- The native endpoint object has the same computed ordinary composite coordinate. -/
def endpointIso (hFG : InjectivesAreOuterAcyclic F G) (n : ℕ) :
    unop ((M.bicomplex G).partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ))) ≅
      ((F ⋙ G).rightDerived n).obj X :=
  ((M.bicomplex G).partialTotalSpectralAbutmentHomologyIso n).unop.symm ≪≫
    (((M.bicomplex G).total (.down ℕ)).homologyUnop n).symm ≪≫ M.abutmentIso G hFG n

variable [PreservesFiniteLimits F]

/-- The horizontal axis uses the ordinary degree-zero unit of the inner functor. -/
def horizontalAxisIso (n : ℕ) : ((M.sequence G).page 2).X (n, 0) ≅ (G.rightDerived n).obj (F.obj X) :=
  M.secondPageIso G n 0 ≪≫ (G.rightDerived n).mapIso (F.rightDerivedZeroIsoSelf.app X)

/-- The vertical axis uses the ordinary degree-zero unit of the outer functor. -/
def verticalAxisIso : ((M.sequence G).page 2).X (0, 1) ≅ G.obj ((F.rightDerived 1).obj X) :=
  M.secondPageIso G 0 1 ≪≫ G.rightDerivedZeroIsoSelf.app ((F.rightDerived 1).obj X)

/-- The degree-one horizontal edge is the native filtration edge in these computed coordinates. -/
def horizontalEdgeOne (hFG : InjectivesAreOuterAcyclic F G) :
    (G.rightDerived 1).obj (F.obj X) ⟶ ((F ⋙ G).rightDerived 1).obj X :=
  (M.horizontalAxisIso G 1).inv ≫ (M.bicomplex G).partialTotalFiveTermLast.unop ≫
    (M.endpointIso G hFG 1).hom

/-- The degree-one vertical edge is the native filtration edge in these computed coordinates. -/
def verticalEdgeOne (hFG : InjectivesAreOuterAcyclic F G) :
    ((F ⋙ G).rightDerived 1).obj X ⟶ G.obj ((F.rightDerived 1).obj X) :=
  (M.endpointIso G hFG 1).inv ≫ (M.bicomplex G).partialTotalFiveTermThird.unop ≫
    (M.verticalAxisIso G).hom

/-- The transgression is the actual second-page differential of the supplied sequence. -/
def transgression : G.obj ((F.rightDerived 1).obj X) ⟶ (G.rightDerived 2).obj (F.obj X) :=
  (M.verticalAxisIso G).inv ≫ ((M.sequence G).page 2).d (0, 1) (2, 0) ≫
    (M.horizontalAxisIso G 2).hom

/-- The degree-two horizontal edge comes from the same native filtration. -/
def horizontalEdgeTwo (hFG : InjectivesAreOuterAcyclic F G) :
    (G.rightDerived 2).obj (F.obj X) ⟶ ((F ⋙ G).rightDerived 2).obj X :=
  (M.horizontalAxisIso G 2).inv ≫ (M.bicomplex G).partialTotalFiveTermFirst.unop ≫
    (M.endpointIso G hFG 2).hom

/-- The four ordinary maps of the supplied-model sequence. -/
def fiveTerm (hFG : InjectivesAreOuterAcyclic F G) : ComposableArrows E 4 :=
  mk₄ (M.horizontalEdgeOne G hFG) (M.verticalEdgeOne G hFG) (M.transgression G)
    (M.horizontalEdgeTwo G hFG)

end SuppliedModel

/-- The chosen construction is a particular supplied model, with its original resolutions unchanged. -/
def chosenSuppliedModel (X : C) : SuppliedModel F X where
  I := injectiveResolution X
  P := cartanEilenbergModel F X

end CategoryTheory.Grothendieck
