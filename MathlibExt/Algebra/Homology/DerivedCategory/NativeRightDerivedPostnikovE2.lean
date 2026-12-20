/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikov
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
import Mathlib.Tactic

/-!
# Ordinary right-derived terms on native Postnikov page two

The original native interval `[q,q+1)` is identified with the single complex
of the original degree-q homology object. The actual derived functor and
its shift compatibility then identify the page-two term at `(p,q)` with
the ordinary p-th right-derived value on that homology object.

Every comparison is constructed from the native interval, the original
single-complex functor and the actual derived functor. No spectral sequence,
resolution-model agreement or page-component isomorphism is an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The actual adjacent native interval is the single complex of the
original homology object. -/
def nativeRightDerivedPostnikovIntervalSingleIso
    (X : DerivedCategory.Plus C) (q : ℤ) :
    nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C)) X q (q+1) ≅
      (DerivedCategory.Plus.singleFunctor C q).obj
        ((DerivedCategory.Plus.homologyFunctor C q).obj X) :=
  (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (C := C) q).app X

/-- The native integer page-two term is the ordinary right-derived value
of the original homology object. -/
def nativeRightDerivedPostnikovOrdinaryE2Iso
    (X : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    ((nativeRightDerivedPostnikovSpectralSequence F X).page 2).X ((p : ℤ),q) ≅
      (F.rightDerived p).obj ((DerivedCategory.Plus.homologyFunctor C q).obj X) :=
  nativeRightDerivedPostnikovPageTwoIntervalIso F X (p : ℤ) q ≪≫
    (DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+q)).mapIso
      (F.rightDerivedFunctorPlus.mapIso
        (nativeRightDerivedPostnikovIntervalSingleIso X q)) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
      F.rightDerivedFunctorPlus (p : ℤ) q).app
      ((DerivedCategory.Plus.homologyFunctor C q).obj X) ≪≫
    (F.rightDerivedFunctorPlusSingleIso p).app
      ((DerivedCategory.Plus.homologyFunctor C q).obj X)

/-- The ordinary reader retains the original interval chart, derived
single-object map and native shift comparisons in that order. -/
@[simp]
theorem nativeRightDerivedPostnikovOrdinaryE2Iso_hom
    (X : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    (nativeRightDerivedPostnikovOrdinaryE2Iso F X p q).hom =
      (nativeRightDerivedPostnikovPageTwoIntervalIso F X (p : ℤ) q).hom ≫
        (DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+q)).map
          (F.rightDerivedFunctorPlus.map
            (nativeRightDerivedPostnikovIntervalSingleIso X q).hom) ≫
        (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
          F.rightDerivedFunctorPlus (p : ℤ) q).hom.app
          ((DerivedCategory.Plus.homologyFunctor C q).obj X) ≫
        (F.rightDerivedFunctorPlusSingleIso p).hom.app
          ((DerivedCategory.Plus.homologyFunctor C q).obj X) := rfl

/-- The ordinary page-two reader is a natural isomorphism, assembled
from the actual interval, single-complex and derived shift comparisons. -/
def nativeRightDerivedPostnikovOrdinaryE2NatIso (p : ℕ) (q : ℤ) :
    nativeRightDerivedPostnikovPageFunctor F 2 (by omega) ⋙
        HomologicalComplex.eval D (ComplexShape.up' (⟨2,-1⟩ : ℤ × ℤ)) ((p : ℤ),q) ≅
      DerivedCategory.Plus.homologyFunctor C q ⋙ F.rightDerived p :=
  nativeRightDerivedPostnikovPageTwoIntervalNatIso F (p : ℤ) q ≪≫
    Functor.isoWhiskerRight
      (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (C := C) q)
      (F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+q)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor C q)
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
        F.rightDerivedFunctorPlus (p : ℤ) q) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor C q)
      (F.rightDerivedFunctorPlusSingleIso p)

unseal Abelian.SpectralObject.spectralSequence in
/-- The functor-level comparison has the original pointwise reader. -/
@[simp]
theorem nativeRightDerivedPostnikovOrdinaryE2NatIso_app
    (X : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    (nativeRightDerivedPostnikovOrdinaryE2NatIso F p q).app X =
      nativeRightDerivedPostnikovOrdinaryE2Iso F X p q := by
  apply Iso.ext
  simp only [nativeRightDerivedPostnikovOrdinaryE2NatIso,
    nativeRightDerivedPostnikovOrdinaryE2Iso, nativeRightDerivedPostnikovIntervalSingleIso,
    nativeRightDerivedPostnikovPageTwoIntervalNatIso, NatIso.ofComponents.app,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, Functor.comp_map,
    Functor.mapIso_hom]

unseal Abelian.SpectralObject.spectralSequence in
/-- Every original derived input map induces the ordinary page-two
map on its original homology object. -/
@[reassoc]
theorem nativeRightDerivedPostnikovOrdinaryE2Iso_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (p : ℕ) (q : ℤ) :
    ((nativeRightDerivedPostnikovPageFunctor F 2 (by omega)).map f).f ((p : ℤ),q) ≫
        (nativeRightDerivedPostnikovOrdinaryE2Iso F Y p q).hom =
      (nativeRightDerivedPostnikovOrdinaryE2Iso F X p q).hom ≫
        (F.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map f) := by
  simpa only [← nativeRightDerivedPostnikovOrdinaryE2NatIso_app,
    Functor.comp_map, HomologicalComplex.eval_map] using
    (nativeRightDerivedPostnikovOrdinaryE2NatIso F p q).hom.naturality f

end CategoryTheory.Functor
