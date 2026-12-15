/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovOrdinaryCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckPostnikov
import Mathlib.Tactic

/-!
# Ordinary coefficient maps of the actual successive-derived Postnikov client

Change either original additive functor in the successive-derived
Postnikov construction. The inner coefficient acts through the original
native derived input; the outer coefficient is the actual native page
coefficient map. The original reader identifies these maps with
RᵖG(Rᑫα) and (Rᵖβ)(RᑫF(X)), in every ordinary degree.

Their two orders agree through native input/coefficient naturality.
The target remains the original successive-derived target; no comparison
with a derived composite or convergence premise is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uE vE wE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  {F F' : C ⥤ D} [F.Additive] [F'.Additive]
  {G G' : D ⥤ E} [G.Additive] [G'.Additive]
  (α : F ⟶ F') (β : G ⟶ G')

/-- The actual inner coefficient is the original derived input map,
followed by the original native page functor. -/
def nativeGrothendieckInnerCoefficientPageNatTrans (r : ℤ) (hr : 2 ≤ r) :
    nativeGrothendieckPostnikovPageFunctor F G r hr ⟶
      nativeGrothendieckPostnikovPageFunctor F' G r hr :=
  Functor.whiskerRight
    (Functor.whiskerLeft (DerivedCategory.Plus.singleFunctor C 0) α.rightDerivedFunctorPlus)
    (nativeRightDerivedPostnikovPageFunctor G r hr)

/-- The actual outer coefficient is the original native page
coefficient map on the original first derived input. -/
def nativeGrothendieckOuterCoefficientPageNatTrans (r : ℤ) (hr : 2 ≤ r) :
    nativeGrothendieckPostnikovPageFunctor F G r hr ⟶
      nativeGrothendieckPostnikovPageFunctor F G' r hr :=
  Functor.whiskerLeft (nativeGrothendieckPostnikovInputFunctor F)
    (nativeRightDerivedPostnikovCoefficientPageNatTrans β r hr)

unseal Abelian.SpectralObject.spectralSequence in
/-- The inner actual page-two coefficient map reads as the ordinary
map RᵖG(Rᑫα) on the original object. -/
@[reassoc]
theorem nativeGrothendieckPostnikovE2Iso_inner_coefficient
    (X : C) (p q : ℕ) :
    ((nativeGrothendieckInnerCoefficientPageNatTrans (G := G) α 2 (by omega)).app X).f
        ((p : ℤ),(q : ℤ)) ≫ (nativeGrothendieckPostnikovE2Iso F' G X p q).hom =
      (nativeGrothendieckPostnikovE2Iso F G X p q).hom ≫
        (G.rightDerived p).map ((NatTrans.rightDerived α q).app X) := by
  let A := (nativeGrothendieckPostnikovInputFunctor F).obj X
  let A' := (nativeGrothendieckPostnikovInputFunctor F').obj X
  let u := α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)
  have hs : (DerivedCategory.Plus.homologyFunctor D (q : ℤ)).map u ≫
        (F'.rightDerivedFunctorPlusSingleIso q).hom.app X =
      (F.rightDerivedFunctorPlusSingleIso q).hom.app X ≫ (NatTrans.rightDerived α q).app X :=
    rightDerivedFunctorPlusSingleIso_coefficient_app α X q
  have hp := nativeRightDerivedPostnikovOrdinaryE2Iso_naturality (F := G) u p (q : ℤ)
  simp only [nativeGrothendieckPostnikovE2Iso, Iso.trans_hom, Functor.mapIso_hom]
  change ((nativeRightDerivedPostnikovPageFunctor G 2 (by omega)).map u).f ((p : ℤ),(q : ℤ)) ≫
      ((nativeRightDerivedPostnikovOrdinaryE2Iso G A' p (q : ℤ)).hom ≫
        (G.rightDerived p).map ((F'.rightDerivedFunctorPlusSingleIso q).hom.app X)) =
    ((nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom ≫
      (G.rightDerived p).map ((F.rightDerivedFunctorPlusSingleIso q).hom.app X)) ≫
        (G.rightDerived p).map ((NatTrans.rightDerived α q).app X)
  calc
    ((nativeRightDerivedPostnikovPageFunctor G 2 (by omega)).map u).f ((p : ℤ),(q : ℤ)) ≫
        ((nativeRightDerivedPostnikovOrdinaryE2Iso G A' p (q : ℤ)).hom ≫
          (G.rightDerived p).map ((F'.rightDerivedFunctorPlusSingleIso q).hom.app X)) =
      ((nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom ≫
        (G.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor D (q : ℤ)).map u)) ≫
          (G.rightDerived p).map ((F'.rightDerivedFunctorPlusSingleIso q).hom.app X) := by
            rw [← Category.assoc, hp]
    _ = (nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom ≫
        ((G.rightDerived p).map ((F.rightDerivedFunctorPlusSingleIso q).hom.app X) ≫
          (G.rightDerived p).map ((NatTrans.rightDerived α q).app X)) := by
            simpa only [Category.assoc, Functor.map_comp] using
              congrArg (fun z => (nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom ≫ z)
                (congrArg (G.rightDerived p).map hs)
    _ = ((nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom ≫
        (G.rightDerived p).map ((F.rightDerivedFunctorPlusSingleIso q).hom.app X)) ≫
          (G.rightDerived p).map ((NatTrans.rightDerived α q).app X) :=
      (Category.assoc _ _ _).symm

unseal Abelian.SpectralObject.spectralSequence in
/-- The outer actual page-two coefficient map reads as the native
ordinary Rᵖβ on the original ordinary RᑫF value. -/
@[reassoc]
theorem nativeGrothendieckPostnikovE2Iso_outer_coefficient
    (X : C) (p q : ℕ) :
    ((nativeGrothendieckOuterCoefficientPageNatTrans (F := F) β 2 (by omega)).app X).f
        ((p : ℤ),(q : ℤ)) ≫ (nativeGrothendieckPostnikovE2Iso F G' X p q).hom =
      (nativeGrothendieckPostnikovE2Iso F G X p q).hom ≫
        (NatTrans.rightDerived β p).app ((F.rightDerived q).obj X) := by
  let A := (nativeGrothendieckPostnikovInputFunctor F).obj X
  have hp := nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient β A p (q : ℤ)
  have hs := (NatTrans.rightDerived β p).naturality ((F.rightDerivedFunctorPlusSingleIso q).hom.app X)
  simp only [nativeGrothendieckPostnikovE2Iso, Iso.trans_hom, Functor.mapIso_hom]
  calc
    ((nativeGrothendieckOuterCoefficientPageNatTrans (F := F) β 2 (by omega)).app X).f
        ((p : ℤ),(q : ℤ)) ≫
        ((nativeRightDerivedPostnikovOrdinaryE2Iso G' A p (q : ℤ)).hom ≫
          (G'.rightDerived p).map ((F.rightDerivedFunctorPlusSingleIso q).hom.app X)) =
      ((nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom ≫
        (NatTrans.rightDerived β p).app ((DerivedCategory.Plus.homologyFunctor D (q : ℤ)).obj A)) ≫
          (G'.rightDerived p).map ((F.rightDerivedFunctorPlusSingleIso q).hom.app X) := by
            rw [← Category.assoc, hp]
    _ = (nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom ≫
        ((G.rightDerived p).map ((F.rightDerivedFunctorPlusSingleIso q).hom.app X) ≫
          (NatTrans.rightDerived β p).app ((F.rightDerived q).obj X)) := by
            rw [Category.assoc, ← hs]
    _ = ((nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom ≫
        (G.rightDerived p).map ((F.rightDerivedFunctorPlusSingleIso q).hom.app X)) ≫
          (NatTrans.rightDerived β p).app ((F.rightDerived q).obj X) := (Category.assoc _ _ _).symm

/-- Both actual coefficient orders agree on every original fixed page. -/
theorem nativeGrothendieckCoefficientPage_two_orders
    (r : ℤ) (hr : 2 ≤ r) :
    nativeGrothendieckInnerCoefficientPageNatTrans (G := G) α r hr ≫
        nativeGrothendieckOuterCoefficientPageNatTrans (F := F') β r hr =
      nativeGrothendieckOuterCoefficientPageNatTrans (F := F) β r hr ≫
        nativeGrothendieckInnerCoefficientPageNatTrans (G := G') α r hr := by
  apply NatTrans.ext
  funext X
  exact (nativeRightDerivedPostnikovCoefficientPageNatTrans β r hr).naturality
    (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual joint coefficient square has the native ordinary
successive-derived coefficient maps in their original order. -/
@[reassoc]
theorem nativeGrothendieckPostnikovE2Iso_joint_coefficient
    (X : C) (p q : ℕ) :
    (((nativeGrothendieckInnerCoefficientPageNatTrans (G := G) α 2 (by omega)).app X).f
        ((p : ℤ),(q : ℤ)) ≫
      ((nativeGrothendieckOuterCoefficientPageNatTrans (F := F') β 2 (by omega)).app X).f
        ((p : ℤ),(q : ℤ))) ≫ (nativeGrothendieckPostnikovE2Iso F' G' X p q).hom =
      (nativeGrothendieckPostnikovE2Iso F G X p q).hom ≫
        (G.rightDerived p).map ((NatTrans.rightDerived α q).app X) ≫
        (NatTrans.rightDerived β p).app ((F'.rightDerived q).obj X) := by
  rw [Category.assoc, nativeGrothendieckPostnikovE2Iso_outer_coefficient,
    ← Category.assoc, nativeGrothendieckPostnikovE2Iso_inner_coefficient, Category.assoc]

end CategoryTheory.Functor
