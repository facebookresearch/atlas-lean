/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The proof-local chart expressions retain the original source formulas from
MathlibExt/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusSingle.lean.
That source records adaptation from AxiomMath/Stacks at
ea58435651f8d008abd1b5ec5e534e75a56957bb under Apache-2.0. These expressions
are retained as source inputs, without a new derivation-factory credit.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedHomotopySingleMapShiftCoherence
public import MathlibExt.Algebra.Homology.DerivedCategory.DerivedSingleHomologyShiftNormalization
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleQhShiftCoherence

/-!
# The original singleton-unit source coefficient chart respects shifts

The source chart is the termwise singleton comparison, lifted to bounded
homotopy complexes, followed by localization and singleton homology.
For additive coefficients between abelian categories, its inverse
commutes with the native cohomology shift from an integer singleton
placement to degree zero.

The comparison retains the original singleton maps and the actual
localization and cohomology shift isomorphisms.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor HomologicalComplex

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

private def sourceSingleQhIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor D n ≅
      HomotopyCategory.Plus.singleFunctor D n ⋙ DerivedCategory.Plus.Qh :=
  Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (DerivedCategory.singleFunctorIsoCompQh D n)

private def sourceUnboundedSingletonIso (n : ℤ) :
    HomotopyCategory.singleFunctor C n ⋙ F.mapHomotopyCategory (.up ℤ) ≅
      F ⋙ HomotopyCategory.singleFunctor D n :=
  isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso C n) _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (F.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (singleMapHomologicalComplex F (.up ℤ) n) _ ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft F (HomotopyCategory.singleFunctorPostcompQuotientIso D n).symm

private def sourceBoundedSingletonIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ≅
      F ⋙ HomotopyCategory.Plus.singleFunctor D n :=
  Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
    (associator _ _ _ ≪≫ isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
      F.mapHomotopyCategoryPlusCompι ≪≫ (associator _ _ _).symm ≪≫
      isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C n) _ ≪≫
      sourceUnboundedSingletonIso F n ≪≫
      isoWhiskerLeft F (HomotopyCategory.Plus.singleFunctorCompιIso D n).symm ≪≫
      (associator _ _ _).symm)

private def sourceLocalizedSingletonIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ≅ F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  (associator _ _ _).symm ≪≫
    isoWhiskerRight (sourceBoundedSingletonIso F n) DerivedCategory.Plus.Qh ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft F (sourceSingleQhIso (D := D) n).symm

private def sourceCoefficientChart (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D n ≅ F :=
  (associator _ _ _).symm ≪≫
    isoWhiskerRight (sourceLocalizedSingletonIso F n) _ ≪≫ associator _ _ _ ≪≫
    isoWhiskerLeft F (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) n) ≪≫
    F.rightUnitor

private def sourceUnboundedObjectIso (n : ℤ) (X : C) :
    (F.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.singleFunctor C n).obj X) ≅
      (HomotopyCategory.singleFunctor D n).obj (F.obj X) :=
  (F.mapHomotopyCategoryFactors (.up ℤ)).app ((CochainComplex.singleFunctor C n).obj X) ≪≫
    (HomotopyCategory.quotient D (.up ℤ)).mapIso
      ((singleMapHomologicalComplex F (.up ℤ) n).app X)

private def sourceBoundedObjectIso (n : ℤ) (X : C) :
    F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C n).obj X) ≅
      (HomotopyCategory.Plus.singleFunctor D n).obj (F.obj X) :=
  (HomotopyCategory.Plus.ι D).preimageIso (sourceUnboundedObjectIso F n X)

private def sourceLocalizedObjectIso (n : ℤ) (X : C) :
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
        ((HomotopyCategory.Plus.singleFunctor C n).obj X) ≅
      (DerivedCategory.Plus.singleFunctor D n).obj (F.obj X) :=
  DerivedCategory.Plus.Qh.mapIso (sourceBoundedObjectIso F n X) ≪≫
    ((sourceSingleQhIso (D := D) n).app (F.obj X)).symm

private def sourceCoefficientObjectIso (n : ℤ) (X : C) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
        ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
          ((HomotopyCategory.Plus.singleFunctor C n).obj X)) ≅ F.obj X :=
  (DerivedCategory.Plus.homologyFunctor D n).mapIso (sourceLocalizedObjectIso F n X) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) n).app (F.obj X)

private theorem sourceCoefficientChart_component (n : ℤ) (X : C) :
    (sourceCoefficientChart F n).app X = sourceCoefficientObjectIso F n X := by
  apply Iso.ext
  simp [sourceCoefficientChart, sourceLocalizedSingletonIso, sourceBoundedSingletonIso,
    sourceUnboundedSingletonIso, sourceCoefficientObjectIso, sourceLocalizedObjectIso,
    sourceBoundedObjectIso, sourceUnboundedObjectIso, sourceSingleQhIso,
    Functor.fullyFaithfulCancelRight_hom_app, Functor.preimageIso, Functor.mapIso,
    HomotopyCategory.Plus.singleFunctorCompιIso, mapHomotopyCategoryPlusCompι,
    HomotopyCategory.singleFunctorPostcompQuotientIso,
    HomotopyCategory.singleFunctorsPostcompQuotientIso, SingleFunctors.evaluation,
    Functor.map_comp, Category.assoc]

private theorem map_shifted_square
    {E E' : Type*} [Category* E] [Category* E'] [HasShift E ℤ] [HasShift E' ℤ]
    {A B A' B' : E} {m : ℤ} (s : A ⟶ B⟦m⟧) (t : A' ⟶ B'⟦m⟧)
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ t = s ≫ b⟦m⟧')
    (G : E ⥤ E') [G.CommShift ℤ] :
    G.map a ≫ ShiftedHom.map t G = ShiftedHom.map s G ≫ (G.map b)⟦m⟧' := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [← G.map_comp_assoc, h, G.map_comp_assoc, G.commShiftIso_hom_naturality]

private theorem sourceSingleQhIso_shift_inv (m a b : ℤ) (hab : m + a = b) (Y : D) :
    (sourceSingleQhIso (D := D) a).inv.app Y ≫
        ((DerivedCategory.Plus.singleFunctors D).shiftIso m a b hab).inv.app Y =
      ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors D).shiftIso m a b hab).inv.app Y)
        DerivedCategory.Plus.Qh ≫ (sourceSingleQhIso (D := D) b).inv.app Y⟦m⟧' := by
  let e : DerivedCategory.Plus.singleFunctors D ≅
      (HomotopyCategory.Plus.singleFunctors D).postcomp DerivedCategory.Plus.Qh :=
    SingleFunctors.isoMk (fun j => sourceSingleQhIso (D := D) j)
      (fun m a b hab => by
        ext Z
        exact DerivedCategory.Plus.singleQhComparison_shift m a b hab Z)
  have hc := congr_app (e.inv.comm m a b hab) Y
  change (((HomotopyCategory.Plus.singleFunctors D).postcomp DerivedCategory.Plus.Qh).shiftIso
      m a b hab).hom.app Y ≫ (sourceSingleQhIso (D := D) a).inv.app Y =
    (sourceSingleQhIso (D := D) b).inv.app Y⟦m⟧' ≫
      ((DerivedCategory.Plus.singleFunctors D).shiftIso m a b hab).hom.app Y at hc
  have hs : (((HomotopyCategory.Plus.singleFunctors D).postcomp DerivedCategory.Plus.Qh).shiftIso
      m a b hab).inv.app Y =
      ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors D).shiftIso m a b hab).inv.app Y)
        DerivedCategory.Plus.Qh := by
    simp only [SingleFunctors.postcomp_shiftIso_inv_app, ShiftedHom.map]
  rw [← hs]
  apply (cancel_epi
    ((((HomotopyCategory.Plus.singleFunctors D).postcomp DerivedCategory.Plus.Qh).shiftIso
      m a b hab).hom.app Y)).1
  simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Category.id_comp]
  rw [reassoc_of% hc, Iso.hom_inv_id_app, Category.comp_id]

private theorem sourceLocalizedObjectIso_shift (n : ℤ) (X : C) :
    (sourceLocalizedObjectIso F n X).hom ≫
        ((DerivedCategory.Plus.singleFunctors D).shiftIso (-n) n 0
          (neg_add_cancel n)).inv.app (F.obj X) =
      ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso (-n) n 0
          (neg_add_cancel n)).inv.app X)
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ≫
        (sourceLocalizedObjectIso F 0 X).hom⟦-n⟧' := by
  let s := ((HomotopyCategory.Plus.singleFunctors C).shiftIso (-n) n 0
    (neg_add_cancel n)).inv.app X
  let t := ((HomotopyCategory.Plus.singleFunctors D).shiftIso (-n) n 0
    (neg_add_cancel n)).inv.app (F.obj X)
  have hh : (sourceBoundedObjectIso F n X).hom ≫ t =
      ShiftedHom.map s F.mapHomotopyCategoryPlus ≫
        (sourceBoundedObjectIso F 0 X).hom⟦-n⟧' := by
    simpa only [sourceBoundedObjectIso, sourceUnboundedObjectIso] using
      F.mapBoundedHomotopySingle_shift_coherence (-n) n 0 (neg_add_cancel n) X
  have hm := map_shifted_square (ShiftedHom.map s F.mapHomotopyCategoryPlus) t
    (sourceBoundedObjectIso F n X).hom (sourceBoundedObjectIso F 0 X).hom hh
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus D ⥤ DerivedCategory.Plus D)
  calc
    _ = DerivedCategory.Plus.Qh.map (sourceBoundedObjectIso F n X).hom ≫
        ShiftedHom.map t DerivedCategory.Plus.Qh ≫
        (sourceSingleQhIso (D := D) 0).inv.app (F.obj X)⟦-n⟧' := by
      simp only [sourceLocalizedObjectIso, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, Category.assoc]
      rw [sourceSingleQhIso_shift_inv]
    _ = ShiftedHom.map (ShiftedHom.map s F.mapHomotopyCategoryPlus)
        DerivedCategory.Plus.Qh ≫
        (DerivedCategory.Plus.Qh.map (sourceBoundedObjectIso F 0 X).hom)⟦-n⟧' ≫
        (sourceSingleQhIso (D := D) 0).inv.app (F.obj X)⟦-n⟧' := by
      rw [reassoc_of% hm]
    _ = _ := by
      simp only [sourceLocalizedObjectIso, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, ShiftedHom.comp_map, Functor.map_comp, Category.assoc]

private theorem sourceCoefficientObjectIso_shift (n : ℤ) (X : C) :
    (sourceCoefficientObjectIso F n X).inv ≫
        (DerivedCategory.Plus.homologyFunctor D 0).shiftMap
          (ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso
            (-n) n 0 (neg_add_cancel n)).inv.app X)
            (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh))
          n 0 (neg_add_cancel n) =
      (sourceCoefficientObjectIso F 0 X).inv := by
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let s := ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso
    (-n) n 0 (neg_add_cancel n)).inv.app X)
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)
  let t := ((DerivedCategory.Plus.singleFunctors D).shiftIso
    (-n) n 0 (neg_add_cancel n)).inv.app (F.obj X)
  have h := congrArg (fun k => H.shiftMap k n 0 (neg_add_cancel n))
    (sourceLocalizedObjectIso_shift F n X)
  rw [Functor.shiftMap_comp', Functor.shiftMap_comp] at h
  have he := congrArg (fun k => k ≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) 0).hom.app (F.obj X)) h
  have hn : H.shiftMap s n 0 (neg_add_cancel n) ≫
      (sourceCoefficientObjectIso F 0 X).hom = (sourceCoefficientObjectIso F n X).hom := by
    simpa only [sourceCoefficientObjectIso, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, DerivedCategory.Plus.singleHomologyShift_normalization] using he.symm
  change (sourceCoefficientObjectIso F n X).inv ≫ H.shiftMap s n 0 (neg_add_cancel n) = _
  apply (cancel_mono (sourceCoefficientObjectIso F 0 X).hom).1
  simp only [Category.assoc, hn, Iso.inv_hom_id]

/-- The original coefficient source chart, displayed using its retained
native expressions, has the same inverse before and after the raw
singleton diagonal path. No compatibility is supplied as a premise. -/
theorem rightDerivedFunctorPlusSingleUnitSourceChart_shift_compatibility (n : ℤ) (X : C) :
    let q : ∀ j : ℤ, DerivedCategory.Plus.singleFunctor D j ≅
        HomotopyCategory.Plus.singleFunctor D j ⋙ DerivedCategory.Plus.Qh :=
      fun j => Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
        (DerivedCategory.singleFunctorIsoCompQh D j)
    let u : ∀ j : ℤ, HomotopyCategory.singleFunctor C j ⋙ F.mapHomotopyCategory (.up ℤ) ≅
        F ⋙ HomotopyCategory.singleFunctor D j :=
      fun j => isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso C j) _ ≪≫
        associator _ _ _ ≪≫ isoWhiskerLeft _ (F.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
        (associator _ _ _).symm ≪≫
        isoWhiskerRight (singleMapHomologicalComplex F (.up ℤ) j) _ ≪≫
        associator _ _ _ ≪≫
        isoWhiskerLeft F (HomotopyCategory.singleFunctorPostcompQuotientIso D j).symm
    let h : ∀ j : ℤ, HomotopyCategory.Plus.singleFunctor C j ⋙ F.mapHomotopyCategoryPlus ≅
        F ⋙ HomotopyCategory.Plus.singleFunctor D j :=
      fun j => Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
        (associator _ _ _ ≪≫ isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C j)
          F.mapHomotopyCategoryPlusCompι ≪≫ (associator _ _ _).symm ≪≫
          isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C j) _ ≪≫
          u j ≪≫ isoWhiskerLeft F (HomotopyCategory.Plus.singleFunctorCompιIso D j).symm ≪≫
          (associator _ _ _).symm)
    let p : ∀ j : ℤ, HomotopyCategory.Plus.singleFunctor C j ⋙
        F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
        F ⋙ DerivedCategory.Plus.singleFunctor D j :=
      fun j => (associator _ _ _).symm ≪≫
        isoWhiskerRight (h j) DerivedCategory.Plus.Qh ≪≫ associator _ _ _ ≪≫
        isoWhiskerLeft F (q j).symm
    let i : ∀ j : ℤ, HomotopyCategory.Plus.singleFunctor C j ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
        DerivedCategory.Plus.homologyFunctor D j ≅ F :=
      fun j => (associator _ _ _).symm ≪≫ isoWhiskerRight (p j) _ ≪≫ associator _ _ _ ≪≫
        isoWhiskerLeft F (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) j) ≪≫
        F.rightUnitor
    (i n).inv.app X ≫ (DerivedCategory.Plus.homologyFunctor D 0).shiftMap
        (ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso
          (-n) n 0 (neg_add_cancel n)).inv.app X)
          (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)) n 0 (neg_add_cancel n) =
      (i 0).inv.app X := by
  dsimp only
  change ((sourceCoefficientChart F n).app X).inv ≫
    (DerivedCategory.Plus.homologyFunctor D 0).shiftMap
      (ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso
        (-n) n 0 (neg_add_cancel n)).inv.app X)
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)) n 0 (neg_add_cancel n) =
    ((sourceCoefficientChart F 0).app X).inv
  rw [sourceCoefficientChart_component F n X, sourceCoefficientChart_component F 0 X]
  exact sourceCoefficientObjectIso_shift F n X

end CategoryTheory.Functor
