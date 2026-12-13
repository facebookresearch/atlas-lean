/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The proof-local coefficient chart expressions retain the original formulas
of RightDerivedFunctorPlusSingle.lean327–346. That source records adaptation
from AxiomMath/Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb under Apache-2.0.
No new singleton or right-derived functor is defined here.
-/
module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleUnitSourceChart
public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleUnitTargetAssembly

/-!
# The original coefficient singleton unit in every degree

The proved source-chart factor and the original raw-unit/target-chart
diagonal identify the retained coefficient-normalized unit in every integer
degree. The actual degree-zero unit inverse then proves normalization for a
left-exact functor. The source factor and unit equation are conclusions of
the imported proofs, rather than hypotheses of this result.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]

/-- The actual original coefficient unit has the same diagonal before and
after moving a singleton to degree zero. -/
theorem rightDerivedFunctorPlusSingleUnit_diagonal (n : ℤ) :
    F.rightDerivedFunctorPlusSingleUnit n ≫
        (associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D n)).inv ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom =
      F.rightDerivedFunctorPlusSingleUnit 0 ≫
        (associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D 0)).inv := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  let qD : ∀ a : ℤ, DerivedCategory.Plus.singleFunctor D a ≅
      HomotopyCategory.Plus.singleFunctor D a ⋙ DerivedCategory.Plus.Qh :=
    fun a => Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
      (DerivedCategory.singleFunctorIsoCompQh D a)
  let u : ∀ a : ℤ, HomotopyCategory.singleFunctor C a ⋙ F.mapHomotopyCategory (.up ℤ) ≅
      F ⋙ HomotopyCategory.singleFunctor D a :=
    fun a => isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso C a) _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (F.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
      (associator _ _ _).symm ≪≫
      isoWhiskerRight (singleMapHomologicalComplex F (.up ℤ) a) _ ≪≫
      associator _ _ _ ≪≫
      isoWhiskerLeft F (HomotopyCategory.singleFunctorPostcompQuotientIso D a).symm
  let h : ∀ a : ℤ, HomotopyCategory.Plus.singleFunctor C a ⋙ F.mapHomotopyCategoryPlus ≅
      F ⋙ HomotopyCategory.Plus.singleFunctor D a :=
    fun a => Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
      (associator _ _ _ ≪≫ isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C a)
        F.mapHomotopyCategoryPlusCompι ≪≫ (associator _ _ _).symm ≪≫
        isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C a) _ ≪≫
        u a ≪≫ isoWhiskerLeft F (HomotopyCategory.Plus.singleFunctorCompιIso D a).symm ≪≫
        (associator _ _ _).symm)
  let p : ∀ a : ℤ, HomotopyCategory.Plus.singleFunctor C a ⋙
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      F ⋙ DerivedCategory.Plus.singleFunctor D a :=
    fun a => (associator _ _ _).symm ≪≫
      isoWhiskerRight (h a) DerivedCategory.Plus.Qh ≪≫ associator _ _ _ ≪≫
      isoWhiskerLeft F (qD a).symm
  let i : ∀ a : ℤ, HomotopyCategory.Plus.singleFunctor C a ⋙
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
      DerivedCategory.Plus.homologyFunctor D a ≅ F :=
    fun a => (associator _ _ _).symm ≪≫ isoWhiskerRight (p a) _ ≪≫ associator _ _ _ ≪≫
      isoWhiskerLeft F (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) a) ≪≫
      F.rightUnitor
  let qC : ∀ a : ℤ, DerivedCategory.Plus.singleFunctor C a ≅
      HomotopyCategory.Plus.singleFunctor C a ⋙ DerivedCategory.Plus.Qh :=
    fun a => Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
      (DerivedCategory.singleFunctorIsoCompQh C a)
  let target := fun a : ℤ =>
    (associator (HomotopyCategory.Plus.singleFunctor C a)
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus)
        (DerivedCategory.Plus.homologyFunctor D a)).symm ≪≫
      isoWhiskerRight
        ((associator (HomotopyCategory.Plus.singleFunctor C a)
            DerivedCategory.Plus.Qh F.rightDerivedFunctorPlus).symm ≪≫
          isoWhiskerRight (qC a).symm F.rightDerivedFunctorPlus)
        (DerivedCategory.Plus.homologyFunctor D a) ≪≫
      associator (DerivedCategory.Plus.singleFunctor C a) F.rightDerivedFunctorPlus
        (DerivedCategory.Plus.homologyFunctor D a)
  let S := HomotopyCategory.Plus.singleFunctors C
  let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let a := fun j : ℤ => (H.shift j).map
    (F.rightDerivedFunctorPlusUnith.app ((S.functor j).obj X))
  let b := fun j : ℤ => (H.shift j).map
    (F.rightDerivedFunctorPlus.map ((qC j).inv.app X))
  let d := (H.shift n).map (((S.postcomp P).shiftIso (-n) n 0
      (neg_add_cancel n)).inv.app X) ≫
    (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app (((S.postcomp P).functor 0).obj X)
  have hSource : (i n).inv.app X ≫ d = (i 0).inv.app X := by
    have hs := F.rightDerivedFunctorPlusSingleUnitSourceChart_shift_compatibility n X
    dsimp only at hs
    change (i n).inv.app X ≫ H.shiftMap
      (ShiftedHom.map ((S.shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) P)
        n 0 (neg_add_cancel n) = (i 0).inv.app X at hs
    simpa only [d, Functor.shiftMap, ShiftedHom.map,
      SingleFunctors.postcomp_shiftIso_inv_app, Category.assoc] using hs
  have hUnit (j : ℤ) : (F.rightDerivedFunctorPlusSingleUnit j).app X =
      (i j).inv.app X ≫ a j ≫ b j := by
    dsimp only [rightDerivedFunctorPlusSingleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    change (i j).inv.app X ≫ a j ≫ (target j).hom.app X = _
    rw [rightDerivedFunctorPlusSingleUnitTargetChart_component]
  have hRaw : a n ≫ b n ≫
      (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X =
        d ≫ a 0 ≫ b 0 := by
    simpa only [Category.assoc] using F.rightDerivedFunctorPlusUnith_targetChart_diagonal n X
  rw [hUnit n, hUnit 0]
  calc
    _ = (i n).inv.app X ≫
        (a n ≫ b n ≫ (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X) := by
      simp only [Category.assoc]
    _ = (i n).inv.app X ≫ (d ≫ a 0 ≫ b 0) :=
      congrArg (fun f => (i n).inv.app X ≫ f) hRaw
    _ = ((i n).inv.app X ≫ d) ≫ a 0 ≫ b 0 := by simp only [Category.assoc]
    _ = _ := by rw [hSource]

/-- In every integer degree, the original coefficient singleton unit is
inverted by the existing unit-normalized shifted singleton reader. -/
theorem rightDerivedFunctorPlusSingleUnit_normalized [PreservesFiniteLimits F] (n : ℤ) :
    F.rightDerivedFunctorPlusSingleUnit n ≫
        (associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D n)).inv ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom = 𝟙 F :=
  (F.rightDerivedFunctorPlusSingleUnit_normalization_iff_diagonal n).2
    (F.rightDerivedFunctorPlusSingleUnit_diagonal n)

end CategoryTheory.Functor
