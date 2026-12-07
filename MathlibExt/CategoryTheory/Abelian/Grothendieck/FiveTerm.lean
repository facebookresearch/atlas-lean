/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.ColumnCollapse
public import MathlibExt.Algebra.Homology.PartialTotalFiveTerm

/-!
# The ordinary Grothendieck five-term exact sequence

The first-quadrant Cartan–Eilenberg sequence gives
`0 → R¹G(FX) → R¹(F ⋙ G)(X) → G(R¹F(X)) → R²G(FX) → R²(F ⋙ G)(X)`.

The edge maps are transported from the finite filtration of the same
total. The middle map is its page-two differential. The degree-zero
identifications use the derived units of the left-exact functors.
Exactness is transported from the partial-total five-term sequence and
the acyclic-column comparison with the composite resolution complex.
-/

@[expose] public noncomputable section

universe uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂
open CategoryTheory.ComposableArrows

namespace CategoryTheory.Grothendieck

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- The spectral endpoint object compared with the composite ordinary derived object. -/
def cartanEilenbergEndpointIso (hFG : InjectivesAreOuterAcyclic F G) (X : A) (n : ℕ) :
    unop ((coefficientBicomplex F G X).partialTotalSpectralObject.
      stableIntervalAbutment (-(n : ℤ))) ≅ ((F ⋙ G).rightDerived n).obj X :=
  ((coefficientBicomplex F G X).partialTotalSpectralAbutmentHomologyIso n).unop.symm ≪≫
    (((coefficientBicomplex F G X).total (.down ℕ)).homologyUnop n).symm ≪≫
    cartanEilenbergAbutmentIso F G hFG X n

/-- The horizontal axis in underived degree zero for the inner functor. -/
def cartanEilenbergHorizontalAxisIso (X : A) (n : ℕ) :
    ((cartanEilenbergSpectralSequence F G X).page 2).X (n, 0) ≅
      (G.rightDerived n).obj (F.obj X) :=
  cartanEilenbergSecondPageIso F G X n 0 ≪≫
    (G.rightDerived n).mapIso ((F.rightDerivedZeroIsoSelf).app X)

/-- The vertical degree-one axis in underived degree zero for the outer functor. -/
def cartanEilenbergVerticalAxisIso (X : A) :
    ((cartanEilenbergSpectralSequence F G X).page 2).X (0, 1) ≅
      G.obj ((F.rightDerived 1).obj X) :=
  cartanEilenbergSecondPageIso F G X 0 1 ≪≫
    G.rightDerivedZeroIsoSelf.app ((F.rightDerived 1).obj X)

private def reversedPartialTotalFiveTerm (X : A) : ComposableArrows C 4 :=
  let B := coefficientBicomplex F G X
  let S := cartanEilenbergHomologicalSequence F G X
  mk₄ (B.partialTotalFiveTermLast.unop) (B.partialTotalFiveTermThird.unop)
    ((CategoryTheory.SpectralSequence.firstQuadrantD2 S).unop)
    (B.partialTotalFiveTermFirst.unop)

private theorem reversedPartialTotalFiveTerm_exact (X : A) :
    (reversedPartialTotalFiveTerm F G X).Exact := by
  let B := coefficientBicomplex F G X
  have h := B.partialTotalFiveTerm_exact
  refine { zero := ?_, exact := ?_ }
  · intro i hi
    cases i with
    | zero =>
      have hz := congrArg Quiver.Hom.unop (h.zero 2 (by decide))
      simpa only [unop_comp, unop_zero] using hz
    | succ i =>
      cases i with
      | zero =>
        have hz := congrArg Quiver.Hom.unop (h.zero 1 (by decide))
        simpa only [unop_comp, unop_zero] using hz
      | succ i =>
        cases i with
        | zero =>
          have hz := congrArg Quiver.Hom.unop (h.zero 0 (by decide))
          simpa only [unop_comp, unop_zero] using hz
        | succ i => omega
  · intro i hi
    cases i with
    | zero => exact (h.exact 2 (by decide)).unop
    | succ i =>
      cases i with
      | zero => exact (h.exact 1 (by decide)).unop
      | succ i =>
        cases i with
        | zero => exact (h.exact 0 (by decide)).unop
        | succ i => omega

/-- The degree-one horizontal edge of the ordinary Grothendieck sequence. -/
def cartanEilenbergHorizontalEdgeOne (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    (G.rightDerived 1).obj (F.obj X) ⟶ ((F ⋙ G).rightDerived 1).obj X :=
  (cartanEilenbergHorizontalAxisIso F G X 1).inv ≫
    (coefficientBicomplex F G X).partialTotalFiveTermLast.unop ≫
      (cartanEilenbergEndpointIso F G hFG X 1).hom

/-- The degree-one vertical edge of the same sequence. -/
def cartanEilenbergVerticalEdgeOne (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    ((F ⋙ G).rightDerived 1).obj X ⟶ G.obj ((F.rightDerived 1).obj X) :=
  (cartanEilenbergEndpointIso F G hFG X 1).inv ≫
    (coefficientBicomplex F G X).partialTotalFiveTermThird.unop ≫
      (cartanEilenbergVerticalAxisIso F G X).hom

/-- The ordinary transgression, obtained from this sequence's page-two differential. -/
def cartanEilenbergTransgression (X : A) :
    G.obj ((F.rightDerived 1).obj X) ⟶ (G.rightDerived 2).obj (F.obj X) :=
  (cartanEilenbergVerticalAxisIso F G X).inv ≫
    ((cartanEilenbergSpectralSequence F G X).page 2).d (0, 1) (2, 0) ≫
      (cartanEilenbergHorizontalAxisIso F G X 2).hom

/-- The degree-two horizontal edge of the same sequence. -/
def cartanEilenbergHorizontalEdgeTwo (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    (G.rightDerived 2).obj (F.obj X) ⟶ ((F ⋙ G).rightDerived 2).obj X :=
  (cartanEilenbergHorizontalAxisIso F G X 2).inv ≫
    (coefficientBicomplex F G X).partialTotalFiveTermFirst.unop ≫
      (cartanEilenbergEndpointIso F G hFG X 2).hom

/-- The four ordinary edge and transgression maps. -/
def cartanEilenbergFiveTerm (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    ComposableArrows C 4 :=
  mk₄ (cartanEilenbergHorizontalEdgeOne F G hFG X)
    (cartanEilenbergVerticalEdgeOne F G hFG X) (cartanEilenbergTransgression F G X)
    (cartanEilenbergHorizontalEdgeTwo F G hFG X)

private def cartanEilenbergFiveTermIso (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    reversedPartialTotalFiveTerm F G X ≅ cartanEilenbergFiveTerm F G hFG X := by
  refine isoMk₄ (cartanEilenbergHorizontalAxisIso F G X 1)
    (cartanEilenbergEndpointIso F G hFG X 1) (cartanEilenbergVerticalAxisIso F G X)
    (cartanEilenbergHorizontalAxisIso F G X 2) (cartanEilenbergEndpointIso F G hFG X 2)
    ?_ ?_ ?_ ?_
  · simp [cartanEilenbergFiveTerm, reversedPartialTotalFiveTerm,
      cartanEilenbergHorizontalEdgeOne, Category.assoc]
  · simp [cartanEilenbergFiveTerm, reversedPartialTotalFiveTerm,
      cartanEilenbergVerticalEdgeOne, Category.assoc]
  · simp [cartanEilenbergFiveTerm, reversedPartialTotalFiveTerm,
      cartanEilenbergTransgression, CategoryTheory.SpectralSequence.firstQuadrantD2,
      cartanEilenbergSpectralSequence, Category.assoc]
  · simp [cartanEilenbergFiveTerm, reversedPartialTotalFiveTerm,
      cartanEilenbergHorizontalEdgeTwo, Category.assoc]

/-- Exactness of the ordinary Grothendieck five-term sequence. -/
theorem cartanEilenbergFiveTerm_exact (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    (cartanEilenbergFiveTerm F G hFG X).Exact :=
  ComposableArrows.exact_of_iso (cartanEilenbergFiveTermIso F G hFG X)
    (reversedPartialTotalFiveTerm_exact F G X)

/-- The sequence begins with the monomorphism from `R¹G(FX)`. -/
instance cartanEilenbergHorizontalEdgeOne_mono
    (hFG : InjectivesAreOuterAcyclic F G) (X : A) :
    Mono (cartanEilenbergHorizontalEdgeOne F G hFG X) := by
  unfold cartanEilenbergHorizontalEdgeOne
  infer_instance

end CategoryTheory.Grothendieck
