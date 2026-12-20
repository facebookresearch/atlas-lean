/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovE2
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovSupport
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFirstQuadrant
import Mathlib.Tactic

/-!
# The native Postnikov sequence for successive right-derived functors

Apply the actual bounded-below right-derived functor of `F` to an object
placed in degree zero, then form the native Postnikov sequence for `G`.
The second page is `RᵖG(RᑫF(X))`, naturally in the original object `X`.
The input is connective by left t-exactness, so the same native construction
has a first-quadrant form.

The full-interval target is the homology of `R⁺G(R⁺F(X[0]))`. Identifying
that target with a derived composite is a separate composition comparison;
it is not an assumption of the construction here.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uE vE wE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- The original object is placed in degree zero before applying the
actual first right-derived functor. -/
def nativeGrothendieckPostnikovInputFunctor : C ⥤ DerivedCategory.Plus D :=
  DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus

/-- The native spectral-object functor belongs to the actual successive
derived image of the original object. -/
def nativeGrothendieckPostnikovSpectralObjectFunctor :
    C ⥤ Abelian.SpectralObject E EInt :=
  nativeGrothendieckPostnikovInputFunctor F ⋙
    nativeRightDerivedPostnikovSpectralObjectFunctor G

/-- The original successive derived image gives the native integer
cohomological spectral sequence. -/
abbrev nativeGrothendieckPostnikovSpectralSequence (X : C) :
    E₂CohomologicalSpectralSequence E :=
  nativeRightDerivedPostnikovSpectralSequence G
    ((nativeGrothendieckPostnikovInputFunctor F).obj X)

/-- Each fixed native page is functorial in the original object. -/
def nativeGrothendieckPostnikovPageFunctor (r : ℤ) (hr : 2 ≤ r) :
    C ⥤ HomologicalComplex E (ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)) :=
  nativeGrothendieckPostnikovInputFunctor F ⋙
    nativeRightDerivedPostnikovPageFunctor G r hr

/-- The actual first derived image of a single object is connective. -/
theorem nativeGrothendieckPostnikovInput_isGE (X : C) :
    ((nativeGrothendieckPostnikovInputFunctor F).obj X).IsGE 0 := by
  exact F.rightDerivedFunctorPlus_obj_isGE
    ((DerivedCategory.Plus.singleFunctor C 0).obj X) 0

/-- The connective original input earns the native first-quadrant
sequence, without an input sequence or acyclicity certificate. -/
abbrev nativeGrothendieckPostnikovSpectralSequenceNat (X : C) := by
  letI := nativeGrothendieckPostnikovInput_isGE F X
  exact nativeRightDerivedPostnikovSpectralSequenceNat G
    ((nativeGrothendieckPostnikovInputFunctor F).obj X)

/-- The native first-quadrant page itself, rather than a supplied
reindexing, reads the successive ordinary right-derived values. -/
def nativeGrothendieckPostnikovNatE2Iso (X : C) (p q : ℕ) :
    ((nativeGrothendieckPostnikovSpectralSequenceNat F G X).page 2).X (p,q) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj X) := by
  letI := nativeGrothendieckPostnikovInput_isGE F X
  exact nativeRightDerivedPostnikovNatOrdinaryE2Iso G
      ((nativeGrothendieckPostnikovInputFunctor F).obj X) p q ≪≫
    (G.rightDerived p).mapIso ((F.rightDerivedFunctorPlusSingleIso q).app X)

/-- The actual second-page term is the successive ordinary
right-derived value on the original object. -/
def nativeGrothendieckPostnikovE2Iso (X : C) (p q : ℕ) :
    ((nativeGrothendieckPostnikovSpectralSequence F G X).page 2).X
        ((p : ℤ),(q : ℤ)) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  nativeRightDerivedPostnikovOrdinaryE2Iso G
      ((nativeGrothendieckPostnikovInputFunctor F).obj X) p (q : ℤ) ≪≫
    (G.rightDerived p).mapIso ((F.rightDerivedFunctorPlusSingleIso q).app X)

/-- The ordinary second-page comparison is natural in the original
object, and retains the actual right-derived single-object comparison. -/
def nativeGrothendieckPostnikovE2NatIso (p q : ℕ) :
    nativeGrothendieckPostnikovPageFunctor F G 2 (by omega) ⋙
        HomologicalComplex.eval E (ComplexShape.up' (⟨2,-1⟩ : ℤ × ℤ))
          ((p : ℤ),(q : ℤ)) ≅
      F.rightDerived q ⋙ G.rightDerived p :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (nativeGrothendieckPostnikovInputFunctor F)
      (nativeRightDerivedPostnikovOrdinaryE2NatIso G p (q : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (F.rightDerivedFunctorPlusSingleIso q) (G.rightDerived p)

unseal Abelian.SpectralObject.spectralSequence in
/-- The functor-level reader has the original pointwise component. -/
@[simp]
theorem nativeGrothendieckPostnikovE2NatIso_app
    (X : C) (p q : ℕ) :
    (nativeGrothendieckPostnikovE2NatIso F G p q).app X =
      nativeGrothendieckPostnikovE2Iso F G X p q := by
  apply Iso.ext
  simp only [nativeGrothendieckPostnikovE2NatIso, nativeGrothendieckPostnikovE2Iso,
    nativeRightDerivedPostnikovOrdinaryE2NatIso_app, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Functor.mapIso_hom]

unseal Abelian.SpectralObject.spectralSequence in
/-- The original object map acts on page two by the successive ordinary
right-derived map, through the earned reader. -/
@[reassoc]
theorem nativeGrothendieckPostnikovE2Iso_naturality
    {X Y : C} (f : X ⟶ Y) (p q : ℕ) :
    ((nativeGrothendieckPostnikovPageFunctor F G 2 (by omega)).map f).f
        ((p : ℤ),(q : ℤ)) ≫ (nativeGrothendieckPostnikovE2Iso F G Y p q).hom =
      (nativeGrothendieckPostnikovE2Iso F G X p q).hom ≫
        (G.rightDerived p).map ((F.rightDerived q).map f) := by
  simpa only [← nativeGrothendieckPostnikovE2NatIso_app,
    Functor.comp_map, HomologicalComplex.eval_map] using
    (nativeGrothendieckPostnikovE2NatIso F G p q).hom.naturality f

/-- The native full-interval target is homology of the actual successive
derived image of the original degree-zero object. -/
def nativeGrothendieckPostnikovFullIntervalIso (X : C) (n : ℤ) :
    (((nativeGrothendieckPostnikovSpectralObjectFunctor F G).obj X).H n).obj
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅
      (DerivedCategory.Plus.homologyFunctor E n).obj
        (G.rightDerivedFunctorPlus.obj
          (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X))) :=
  nativeRightDerivedPostnikovFullIntervalIso G
    ((nativeGrothendieckPostnikovInputFunctor F).obj X) n

end CategoryTheory.Functor
