/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.ResolutionInput
public import MathlibExt.Algebra.Homology.CartanEilenberg.NormalizedExistence
public import MathlibExt.Algebra.Homology.CartanEilenberg.RowComplexSplitting
public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyResolution
public import MathlibExt.Algebra.Homology.CartanEilenberg.SplitCoefficientNaturality
public import MathlibExt.Algebra.Homology.PartialTotalSecondPageVerticalHomology
public import MathlibExt.Algebra.Homology.SpectralSequence.Opposite
public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality
public import MathlibExt.CategoryTheory.Abelian.Injective.ResolutionOppositeAvailability

/-!
# The ordinary Grothendieck sequence from Cartan–Eilenberg resolutions

Apply `F` to the chosen injective resolution of `X`, take its opposite
nonnegative chain complex, and choose the zero-normalized projective
Cartan–Eilenberg resolution in `Bᵒᵖ`. Applying `G.op` gives the
first-quadrant bicomplex used below.

The sequence is the partial-total spectral sequence of that bicomplex,
transported to `C` by opposites. Split original-direction rows commute
with `G.op`; their homology complexes are projective resolutions of
`R^q F(X)`. This identifies the second page with `R^p G(R^q F(X))`.
The comparison with `R^(p+q)(F ⋙ G)(X)` is constructed separately from
the Grothendieck acyclicity condition on `F` of injectives.
-/

@[expose] public noncomputable section

universe uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂

namespace CategoryTheory.Grothendieck

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]

/-- The nonnegative projective Cartan–Eilenberg model for the opposite of `F(I_X)`. -/
def cartanEilenbergModel (X : A) :
    HomologicalComplex.CartanEilenbergResolution
      (oppositeResolutionInput F (injectiveResolution X)) :=
  HomologicalComplex.CartanEilenbergResolution.ofNormalized _

/-- The coefficient bicomplex, with outer resolution degree first. -/
def coefficientBicomplex (X : A) : HomologicalComplex₂ Cᵒᵖ (.down ℕ) (.down ℕ) :=
  ((G.op.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
    (cartanEilenbergModel F X).bicomplex

@[simp]
lemma coefficientBicomplex_X_X (X : A) (p q : ℕ) :
    ((coefficientBicomplex F G X).X p).X q =
      G.op.obj ((((cartanEilenbergModel F X).bicomplex).X p).X q) := rfl

/-- The homological sequence of the first-quadrant coefficient bicomplex. -/
def cartanEilenbergHomologicalSequence (X : A) :
    SpectralSequence Cᵒᵖ
      (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 1 :=
  (coefficientBicomplex F G X).partialTotalSpectralObject.spectralSequence
    CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The ordinary cohomological sequence, with each original page differential unopped. -/
def cartanEilenbergSpectralSequence (X : A) :
    SpectralSequence C
      (fun r => (ComplexShape.spectralSequenceNat (-r, r - 1)).symm) 1 :=
  SpectralSequence.unopSequence (cartanEilenbergHomologicalSequence F G X)

/-- The reversed page shape has cohomological bidegree `(r,1-r)`. -/
lemma cartanEilenbergPageShape_rel (r : ℤ) (a b : ℕ × ℕ) :
    (ComplexShape.spectralSequenceNat (-r, r - 1)).symm.Rel a b ↔
      (a.1 : ℤ) + r = b.1 ∧ (a.2 : ℤ) + (1 - r) = b.2 := by
  change (b.1 : ℤ) + (-r) = a.1 ∧ (b.2 : ℤ) + (r - 1) = a.2 ↔ _
  constructor <;> intro h <;> constructor <;> omega

/-- The second page in the opposite coefficient category, computed with
the original-direction homology resolution of the same model. -/
def cartanEilenbergSecondPageOppIso (X : A) (p q : ℕ) :
    ((cartanEilenbergHomologicalSequence F G X).page 2).X (p, q) ≅
      (G.op.leftDerived p).obj (op ((F.rightDerived q).obj X)) :=
  (coefficientBicomplex F G X).partialTotalSecondPageVerticalHomologyIso p q ≪≫
    HomologicalComplex.homologyMapIso
      (verticalHomologyComplexMapFunctorIso (cartanEilenbergModel F X).bicomplex q
        (cartanEilenbergModel F X).rowComplexSplitting G.op) p ≪≫
    (((cartanEilenbergModel F X).cartanEilenbergVerticalHomologyResolution q).
      isoLeftDerivedObj G.op p).symm ≪≫
    (G.op.leftDerived p).mapIso (oppositeInputHomologyIso F (injectiveResolution X) q)

/-- The second page in ordinary right-derived notation, for arbitrary
nonnegative horizontal and vertical degrees. -/
def cartanEilenbergSecondPageIso (X : A) (p q : ℕ) :
    ((cartanEilenbergSpectralSequence F G X).page 2).X (p, q) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  (cartanEilenbergSecondPageOppIso F G X p q).unop.symm ≪≫
    (G.rightDerivedOpIsoApp p ((F.rightDerived q).obj X)).symm

/-- The degree-two differential uses the page-two differential of this
same spectral sequence under its two computed object identifications. -/
def cartanEilenbergD2 (X : A) :
    (G.rightDerived 0).obj ((F.rightDerived 1).obj X) ⟶
      (G.rightDerived 2).obj ((F.rightDerived 0).obj X) :=
  (cartanEilenbergSecondPageIso F G X 0 1).inv ≫
    ((cartanEilenbergSpectralSequence F G X).page 2).d (0, 1) (2, 0) ≫
      (cartanEilenbergSecondPageIso F G X 2 0).hom

end CategoryTheory.Grothendieck
