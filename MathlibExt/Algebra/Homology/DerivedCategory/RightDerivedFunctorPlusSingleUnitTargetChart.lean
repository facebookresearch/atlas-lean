/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.SingleQhShiftCoherence
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation

/-!
# The original singleton-unit target chart and the native diagonal

The target coefficient chart uses the fully faithful singleton-localization
comparison, followed by the actual right-derived functor and cohomology.
The native shift coherence of that same comparison gives a morphism of
singleton families. Its inverse commutes with the negative singleton shift,
so the target coefficient chart agrees with the native homotopy-family
diagonal in every integer degree. No chart compatibility is supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]

/-- The literal original target chart has the coefficient component given
by the inverse native singleton-localization comparison. -/
theorem rightDerivedFunctorPlusSingleUnitTargetChart_component (n : ℤ) (X : C) :
    let q := Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
      (DerivedCategory.singleFunctorIsoCompQh C n)
    let chart := (Functor.associator (HomotopyCategory.Plus.singleFunctor C n)
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus)
        (DerivedCategory.Plus.homologyFunctor D n)).symm ≪≫
      isoWhiskerRight
        ((Functor.associator (HomotopyCategory.Plus.singleFunctor C n)
            DerivedCategory.Plus.Qh F.rightDerivedFunctorPlus).symm ≪≫
          isoWhiskerRight q.symm F.rightDerivedFunctorPlus)
        (DerivedCategory.Plus.homologyFunctor D n) ≪≫
      Functor.associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
        (DerivedCategory.Plus.homologyFunctor D n)
    chart.hom.app X = (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map (q.inv.app X)) := by
  dsimp only
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

/-- The original target coefficient chart followed by the shifted single
reader is the native negative-shift diagonal followed by the original
degree-zero target chart. -/
theorem rightDerivedFunctorPlusSingleUnitTargetChart_diagonal (n : ℤ) (X : C) :
    let q : ∀ a : ℤ, DerivedCategory.Plus.singleFunctor C a ≅
        HomotopyCategory.Plus.singleFunctor C a ⋙ DerivedCategory.Plus.Qh :=
      fun a => Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
        (DerivedCategory.singleFunctorIsoCompQh C a)
    let S := HomotopyCategory.Plus.singleFunctors C
    let R := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor D 0
    (H.shift n).map (F.rightDerivedFunctorPlus.map ((q n).inv.app X)) ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X =
      (H.shift n).map (((S.postcomp R).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
        (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app (((S.postcomp R).functor 0).obj X) ≫
        (H.shift 0).map (F.rightDerivedFunctorPlus.map ((q 0).inv.app X)) := by
  dsimp only
  let q : ∀ a : ℤ, DerivedCategory.Plus.singleFunctor C a ≅
      HomotopyCategory.Plus.singleFunctor C a ⋙ DerivedCategory.Plus.Qh :=
    fun a => Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
      (DerivedCategory.singleFunctorIsoCompQh C a)
  let SD := DerivedCategory.Plus.singleFunctors C
  let SH := HomotopyCategory.Plus.singleFunctors C
  let S := SD.postcomp F.rightDerivedFunctorPlus
  let T := SH.postcomp (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus)
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let eQ : SD ≅ SH.postcomp DerivedCategory.Plus.Qh :=
    SingleFunctors.isoMk q (fun m a b hab => by
      ext Y
      simpa only [whiskerRight_app] using
        DerivedCategory.Plus.singleQhComparison_shift m a b hab Y)
  let e : S ≅ T :=
    (SingleFunctors.postcompFunctor C ℤ F.rightDerivedFunctorPlus).mapIso eQ ≪≫
      SingleFunctors.postcompPostcompIso SH DerivedCategory.Plus.Qh F.rightDerivedFunctorPlus
  let φ : T ⟶ S := e.inv
  have hφ (a : ℤ) : (φ.hom a).app X =
      F.rightDerivedFunctorPlus.map ((q a).inv.app X) := by
    simp only [φ, e, eQ, Iso.trans_inv, SingleFunctors.comp_hom,
      SingleFunctors.postcompFunctor, SingleFunctors.postcompPostcompIso,
      SingleFunctors.isoMk, Functor.mapIso, NatTrans.comp_app,
      whiskerRight_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  have hc := congr_app (φ.comm (-n) n 0 (neg_add_cancel n)) X
  dsimp only [whiskerRight_app] at hc
  have hi : (φ.hom n).app X ≫ (S.shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X =
      (T.shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X ≫ ((φ.hom 0).app X)⟦-n⟧' := by
    apply (cancel_mono ((S.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app X)).mp
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [Category.assoc, ← hc, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have hd := congrArg (fun f => (H.shift n).map f ≫
      (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app ((S.functor 0).obj X)) hi
  simp only [Functor.map_comp, Category.assoc] at hd
  rw [H.shiftIso_hom_naturality] at hd
  have hS : (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X =
      (H.shift n).map ((S.shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
        (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app ((S.functor 0).obj X) := by
    simp only [S, SD, H, rightDerivedFunctorPlusSingleHomologyIsoZero,
      DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      whiskerLeft_app, whiskerRight_app, SingleFunctors.postcomp_shiftIso_inv_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id]
  rw [hφ n, hφ 0, ← hS] at hd
  exact hd

/-- The literal retained target coefficient charts commute with the native
singleton diagonal after the actual associators. The source chart and full
unit-normalization equation are not assumptions or conclusions of this theorem. -/
theorem rightDerivedFunctorPlusSingleUnitTargetChart_shift_compatibility (n : ℤ) (X : C) :
    let q : ∀ a : ℤ, DerivedCategory.Plus.singleFunctor C a ≅
        HomotopyCategory.Plus.singleFunctor C a ⋙ DerivedCategory.Plus.Qh :=
      fun a => Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
        (DerivedCategory.singleFunctorIsoCompQh C a)
    let chart := fun a : ℤ =>
      (Functor.associator (HomotopyCategory.Plus.singleFunctor C a)
          (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus)
          (DerivedCategory.Plus.homologyFunctor D a)).symm ≪≫
        isoWhiskerRight
          ((Functor.associator (HomotopyCategory.Plus.singleFunctor C a)
              DerivedCategory.Plus.Qh F.rightDerivedFunctorPlus).symm ≪≫
            isoWhiskerRight (q a).symm F.rightDerivedFunctorPlus)
          (DerivedCategory.Plus.homologyFunctor D a) ≪≫
        Functor.associator (DerivedCategory.Plus.singleFunctor C a) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D a)
    let S := HomotopyCategory.Plus.singleFunctors C
    let R := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor D 0
    (chart n).hom.app X ≫
        (Functor.associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D n)).inv.app X ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X =
      (H.shift n).map (((S.postcomp R).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
        (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app (((S.postcomp R).functor 0).obj X) ≫
        (chart 0).hom.app X ≫
        (Functor.associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D 0)).inv.app X := by
  dsimp only
  simpa only [rightDerivedFunctorPlusSingleUnitTargetChart_component,
    Functor.associator_inv_app, Category.assoc, Category.id_comp, Category.comp_id] using
      rightDerivedFunctorPlusSingleUnitTargetChart_diagonal F n X

end CategoryTheory.Functor
