/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.FullSubcategory

/-!
# Bounded injective complexes and the bounded right-derived functor

Let C and D be abelian categories, let C have enough injectives, and let
F : C → D be additive. A quasi-isomorphism u : K → J of bounded-below
cochain complexes, with injective terms in J, identifies F(J) with R⁺F(K).
The comparison preserves the derived unit and is natural in commuting
augmentation squares, cochain homotopies, and natural transformations of F.
Applying cohomology gives Hⁿ(F(J)) ≅ Hⁿ(R⁺F(K)) for every integer n.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "QD" => (DerivedCategory.Plus.Q : CochainComplex.Plus D ⥤ DerivedCategory.Plus D)
local notation "HP" => DerivedCategory.Plus.homologyFunctor D

private def injectivePlusLift (J : CochainComplex.Plus C)
    [∀ n : ℤ, Injective (J.obj.X n)] : CochainComplex.Plus (InjectiveObject C) := by
  let b := Classical.choose J.property
  letI : J.obj.IsStrictlyGE b := Classical.choose_spec J.property
  let L := HomologicalComplex.liftObjectProperty (isInjective C) J.obj (fun n => inferInstance)
  refine ⟨L, ⟨b, ?_⟩⟩
  apply (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff
    L (InjectiveObject.ι C) b).mp
  change J.obj.IsStrictlyGE b
  infer_instance

/-- A bounded-below complex with injective terms is K-injective. -/
theorem boundedInjectiveModel_isKInjective (J : CochainComplex.Plus C)
    [∀ n : ℤ, Injective (J.obj.X n)] : J.obj.IsKInjective := by
  obtain ⟨b, hb⟩ := J.property
  letI : J.obj.IsStrictlyGE b := hb
  exact CochainComplex.isKInjective_of_injective J.obj b

variable (F : C ⥤ D) [F.Additive]

private instance nativeUnit_isIso_at_injectiveModel (J : CochainComplex.Plus C)
    [∀ n : ℤ, Injective (J.obj.X n)] : IsIso (F.rightDerivedFunctorPlusUnit.app J) := by
  change IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj (injectivePlusLift J)))
  infer_instance

private instance localizedModelUnit_isIso {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] : IsIso ((QC).map u) :=
  Localization.inverts QC (CochainComplex.Plus.quasiIso C) u (by
    change QuasiIso u.hom
    infer_instance)

/-- The unit at J and the inverse of the localized quasi-isomorphism u give F(J) ≅ R⁺F(K). -/
def boundedInjectiveModelDerivedPlusIso {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] :
    (QD).obj (F.mapCochainComplexPlus.obj J) ≅ F.rightDerivedFunctorPlus.obj ((QC).obj K) :=
  by
    letI : IsIso (F.rightDerivedFunctorPlusUnit.app J) := by
      exact nativeUnit_isIso_at_injectiveModel F J
    letI : IsIso ((QC).map u) := by
      exact localizedModelUnit_isIso u
    exact asIso (F.rightDerivedFunctorPlusUnit.app J) ≪≫
      (F.rightDerivedFunctorPlus.mapIso (asIso ((QC).map u))).symm

/-- Composing F(u) with the comparison gives the derived unit at K. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_unit {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] :
    (QD).map (F.mapCochainComplexPlus.map u) ≫ (boundedInjectiveModelDerivedPlusIso F u).hom =
      F.rightDerivedFunctorPlusUnit.app K := by
  simp only [boundedInjectiveModelDerivedPlusIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_inv]
  have hu : (QD).map (F.mapCochainComplexPlus.map u) ≫
      F.rightDerivedFunctorPlusUnit.app J =
    F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map ((QC).map u) := by
    simpa only [Functor.comp_map] using F.rightDerivedFunctorPlusUnit.naturality u
  rw [← Category.assoc, hu, Category.assoc]
  have hm := F.rightDerivedFunctorPlus.map_comp ((QC).map u) (CategoryTheory.inv ((QC).map u))
  rw [asIso_inv]
  calc
    _ = F.rightDerivedFunctorPlusUnit.app K ≫
        F.rightDerivedFunctorPlus.map ((QC).map u ≫ CategoryTheory.inv ((QC).map u)) :=
      congrArg (fun a => F.rightDerivedFunctorPlusUnit.app K ≫ a) hm.symm
    _ = F.rightDerivedFunctorPlusUnit.app K := by
      rw [IsIso.hom_inv_id, Functor.map_id]
      exact Category.comp_id _

/-- Composing the comparison with R⁺F(u) gives the derived unit at J. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_localizedUnit
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] :
    (boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map u) =
      F.rightDerivedFunctorPlusUnit.app J := by
  simp only [boundedInjectiveModelDerivedPlusIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_inv]
  rw [asIso_inv]
  calc
    _ = F.rightDerivedFunctorPlusUnit.app J ≫
        F.rightDerivedFunctorPlus.map (CategoryTheory.inv ((QC).map u) ≫ (QC).map u) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun a => F.rightDerivedFunctorPlusUnit.app J ≫ a)
          (F.rightDerivedFunctorPlus.map_comp (CategoryTheory.inv ((QC).map u)) ((QC).map u)).symm)
    _ = F.rightDerivedFunctorPlusUnit.app J := by
      rw [IsIso.inv_hom_id, Functor.map_id]
      exact Category.comp_id _

private theorem boundedInjectiveModelDerivedPlusIso_naturality_localized
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : (QC).map u ≫ (QC).map g = (QC).map f ≫ (QC).map u') :
    (QD).map (F.mapCochainComplexPlus.map g) ≫ (boundedInjectiveModelDerivedPlusIso F u').hom =
      (boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map f) := by
  apply (cancel_mono (F.rightDerivedFunctorPlus.map ((QC).map u'))).mp
  rw [Category.assoc, boundedInjectiveModelDerivedPlusIso_localizedUnit]
  calc
    (QD).map (F.mapCochainComplexPlus.map g) ≫ F.rightDerivedFunctorPlusUnit.app J' =
        F.rightDerivedFunctorPlusUnit.app J ≫ F.rightDerivedFunctorPlus.map ((QC).map g) :=
      F.rightDerivedFunctorPlusUnit.naturality g
    _ = ((boundedInjectiveModelDerivedPlusIso F u).hom ≫
          F.rightDerivedFunctorPlus.map ((QC).map u)) ≫
          F.rightDerivedFunctorPlus.map ((QC).map g) := by
      rw [boundedInjectiveModelDerivedPlusIso_localizedUnit]
    _ = (boundedInjectiveModelDerivedPlusIso F u).hom ≫
          F.rightDerivedFunctorPlus.map ((QC).map u ≫ (QC).map g) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (boundedInjectiveModelDerivedPlusIso F u).hom ≫
          F.rightDerivedFunctorPlus.map ((QC).map f ≫ (QC).map u') := by rw [h]
    _ = ((boundedInjectiveModelDerivedPlusIso F u).hom ≫
          F.rightDerivedFunctorPlus.map ((QC).map f)) ≫
          F.rightDerivedFunctorPlus.map ((QC).map u') := by
      rw [Functor.map_comp, Category.assoc]

/-- The comparison is natural in a commuting square of augmentations. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_naturality
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : u ≫ g = f ≫ u') :
    (QD).map (F.mapCochainComplexPlus.map g) ≫ (boundedInjectiveModelDerivedPlusIso F u').hom =
      (boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map f) := by
  apply boundedInjectiveModelDerivedPlusIso_naturality_localized F u u' f g
  simpa only [Functor.map_comp] using congrArg (QC).map h

/-- An augmentation square up to cochain homotopy gives the same naturality equation. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_naturality_homotopy
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : Homotopy (u.hom ≫ g.hom) (f.hom ≫ u'.hom)) :
    (QD).map (F.mapCochainComplexPlus.map g) ≫ (boundedInjectiveModelDerivedPlusIso F u').hom =
      (boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map f) := by
  apply boundedInjectiveModelDerivedPlusIso_naturality_localized F u u' f g
  apply DerivedCategory.Plus.ι.map_injective
  change DerivedCategory.Q.map u.hom ≫ DerivedCategory.Q.map g.hom =
    DerivedCategory.Q.map f.hom ≫ DerivedCategory.Q.map u'.hom
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact DerivedCategory.Q_map_eq_of_homotopy C h

/-- Cohomology of the bounded injective complex gives Hⁿ(F(J)) ≅ Hⁿ(R⁺F(K)). -/
def boundedInjectiveModelRightDerivedPlusCohomologyIso
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj J.obj).homology n ≅
      (HP n).obj (F.rightDerivedFunctorPlus.obj ((QC).obj K)) :=
  ((DerivedCategory.homologyFunctorFactors.{wD, vD, uD} D n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj J.obj)).symm ≪≫
    (HP n).mapIso (boundedInjectiveModelDerivedPlusIso F u)

/-- The cohomology morphism induced by the derived unit at a bounded-below complex. -/
def rightDerivedPlusCohomologyUnit (K : CochainComplex.Plus C) (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology n ⟶
      (HP n).obj (F.rightDerivedFunctorPlus.obj ((QC).obj K)) :=
  (DerivedCategory.homologyFunctorFactors.{wD, vD, uD} D n).inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
    (HP n).map (F.rightDerivedFunctorPlusUnit.app K)

/-- The cohomology map of F(u) followed by the comparison equals the cohomology unit at K. -/
@[reassoc]
theorem boundedInjectiveModelRightDerivedPlusCohomologyIso_unit
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom) n ≫
        (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom =
      rightDerivedPlusCohomologyUnit F K n := by
  let e := DerivedCategory.homologyFunctorFactors.{wD, vD, uD} D n
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom) n ≫
      (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
        (HP n).map (boundedInjectiveModelDerivedPlusIso F u).hom) =
    e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
      (HP n).map (F.rightDerivedFunctorPlusUnit.app K)
  have he : homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom) n ≫
      (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
        (HP n).map ((boundedInjectiveModelDerivedPlusIso F u).hom)) =
    e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
      (HP n).map ((QD).map (F.mapCochainComplexPlus.map u)) ≫
        (HP n).map ((boundedInjectiveModelDerivedPlusIso F u).hom) := by
    have hn := e.inv.naturality ((F.mapHomologicalComplex (.up ℤ)).map u.hom)
    change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom) n ≫ e.inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) =
      e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ (HP n).map ((QD).map
        (F.mapCochainComplexPlus.map u)) at hn
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun a => a ≫ (HP n).map ((boundedInjectiveModelDerivedPlusIso F u).hom)) hn)).trans
        (Category.assoc _ _ _)
  rw [he]
  calc
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ (HP n).map
        ((QD).map (F.mapCochainComplexPlus.map u) ≫ (boundedInjectiveModelDerivedPlusIso F u).hom)
          :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ a)
        ((HP n).map_comp ((QD).map (F.mapCochainComplexPlus.map u))
          ((boundedInjectiveModelDerivedPlusIso F u).hom)).symm
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ (HP n).map
        (F.rightDerivedFunctorPlusUnit.app K) :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ (HP n).map a)
        (boundedInjectiveModelDerivedPlusIso_unit F u)

/-- The cohomology comparison is natural in a commuting square of augmentations. -/
@[reassoc]
theorem boundedInjectiveModelRightDerivedPlusCohomologyIso_naturality
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : u ≫ g = f ≫ u') (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫
        (boundedInjectiveModelRightDerivedPlusCohomologyIso F u' n).hom =
      (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom ≫
        (HP n).map (F.rightDerivedFunctorPlus.map ((QC).map f)) := by
  let e := DerivedCategory.homologyFunctorFactors.{wD, vD, uD} D n
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫
      (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J'.obj) ≫
        (HP n).map (boundedInjectiveModelDerivedPlusIso F u').hom) =
    (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
      (HP n).map (boundedInjectiveModelDerivedPlusIso F u).hom) ≫
        (HP n).map (F.rightDerivedFunctorPlus.map ((QC).map f))
  have he : homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫
      (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J'.obj) ≫
        (HP n).map ((boundedInjectiveModelDerivedPlusIso F u').hom)) =
    e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
      (HP n).map ((QD).map (F.mapCochainComplexPlus.map g)) ≫
        (HP n).map ((boundedInjectiveModelDerivedPlusIso F u').hom) := by
    have hn := e.inv.naturality ((F.mapHomologicalComplex (.up ℤ)).map g.hom)
    change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫ e.inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj J'.obj) =
      e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map ((QD).map
        (F.mapCochainComplexPlus.map g)) at hn
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun a => a ≫ (HP n).map ((boundedInjectiveModelDerivedPlusIso F u').hom)) hn)).trans
        (Category.assoc _ _ _)
  rw [he]
  calc
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map
        ((QD).map (F.mapCochainComplexPlus.map g) ≫ (boundedInjectiveModelDerivedPlusIso F
          u').hom) :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ a)
        ((HP n).map_comp ((QD).map (F.mapCochainComplexPlus.map g))
          ((boundedInjectiveModelDerivedPlusIso F u').hom)).symm
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map
        ((boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map
          f)) :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map a)
        (boundedInjectiveModelDerivedPlusIso_naturality F u u' f g h)
    _ = _ := by
      simp only [Functor.map_comp]
      exact (Category.assoc _ _ _).symm

/-- The cohomology comparison is natural in augmentation squares up to cochain homotopy. -/
@[reassoc]
theorem boundedInjectiveModelRightDerivedPlusCohomologyIso_naturality_homotopy
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J')
    (h : Homotopy (u.hom ≫ g.hom) (f.hom ≫ u'.hom)) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫
        (boundedInjectiveModelRightDerivedPlusCohomologyIso F u' n).hom =
      (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom ≫
        (HP n).map (F.rightDerivedFunctorPlus.map ((QC).map f)) := by
  let e := DerivedCategory.homologyFunctorFactors.{wD, vD, uD} D n
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫
      (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J'.obj) ≫
        (HP n).map (boundedInjectiveModelDerivedPlusIso F u').hom) =
    (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
      (HP n).map (boundedInjectiveModelDerivedPlusIso F u).hom) ≫
        (HP n).map (F.rightDerivedFunctorPlus.map ((QC).map f))
  have he : homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫
      (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J'.obj) ≫
        (HP n).map ((boundedInjectiveModelDerivedPlusIso F u').hom)) =
    e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
      (HP n).map ((QD).map (F.mapCochainComplexPlus.map g)) ≫
        (HP n).map ((boundedInjectiveModelDerivedPlusIso F u').hom) := by
    have hn := e.inv.naturality ((F.mapHomologicalComplex (.up ℤ)).map g.hom)
    change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫ e.inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj J'.obj) =
      e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map ((QD).map
        (F.mapCochainComplexPlus.map g)) at hn
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun a => a ≫ (HP n).map ((boundedInjectiveModelDerivedPlusIso F u').hom)) hn)).trans
        (Category.assoc _ _ _)
  rw [he]
  calc
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map
        ((QD).map (F.mapCochainComplexPlus.map g) ≫ (boundedInjectiveModelDerivedPlusIso F
          u').hom) :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ a)
        ((HP n).map_comp ((QD).map (F.mapCochainComplexPlus.map g))
          ((boundedInjectiveModelDerivedPlusIso F u').hom)).symm
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map
        ((boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map
          f)) :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map a)
        (boundedInjectiveModelDerivedPlusIso_naturality_homotopy F u u' f g h)
    _ = _ := by
      simp only [Functor.map_comp]
      exact (Category.assoc _ _ _).symm

/-- The comparison commutes with natural transformations between additive functors. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_coefficient
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] :
    (boundedInjectiveModelDerivedPlusIso F u).hom ≫ α.rightDerivedFunctorPlus.app ((QC).obj K) =
      (QD).map (α.mapCochainComplexPlus.app J) ≫ (boundedInjectiveModelDerivedPlusIso G u).hom := by
  simp only [boundedInjectiveModelDerivedPlusIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_inv]
  rw [Category.assoc, α.rightDerivedFunctorPlus.naturality (asIso ((QC).map u)).inv,
    ← Category.assoc, α.rightDerivedFunctorPlus_fac_app J, Category.assoc]

/-- The cohomology comparison commutes with natural transformations between additive functors. -/
@[reassoc]
theorem boundedInjectiveModelRightDerivedPlusCohomologyIso_coefficient
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app J.obj) n ≫
        (boundedInjectiveModelRightDerivedPlusCohomologyIso G u n).hom =
      (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom ≫
        (HP n).map (α.rightDerivedFunctorPlus.app ((QC).obj K)) := by
  let e := DerivedCategory.homologyFunctorFactors.{wD, vD, uD} D n
  change homologyMap ((α.mapHomologicalComplex (.up ℤ)).app J.obj) n ≫
      (e.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
        (HP n).map (boundedInjectiveModelDerivedPlusIso G u).hom) =
    (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
      (HP n).map (boundedInjectiveModelDerivedPlusIso F u).hom) ≫
        (HP n).map (α.rightDerivedFunctorPlus.app ((QC).obj K))
  have he : homologyMap ((α.mapHomologicalComplex (.up ℤ)).app J.obj) n ≫
      (e.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
        (HP n).map ((boundedInjectiveModelDerivedPlusIso G u).hom)) =
    e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫
      (HP n).map ((QD).map (α.mapCochainComplexPlus.app J)) ≫
        (HP n).map ((boundedInjectiveModelDerivedPlusIso G u).hom) := by
    have hn := e.inv.naturality ((α.mapHomologicalComplex (.up ℤ)).app J.obj)
    change homologyMap ((α.mapHomologicalComplex (.up ℤ)).app J.obj) n ≫ e.inv.app
      ((G.mapHomologicalComplex (.up ℤ)).obj J.obj) =
      e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map ((QD).map
        (α.mapCochainComplexPlus.app J)) at hn
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun a => a ≫ (HP n).map ((boundedInjectiveModelDerivedPlusIso G u).hom)) hn)).trans
        (Category.assoc _ _ _)
  rw [he]
  calc
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map
        ((QD).map (α.mapCochainComplexPlus.app J) ≫ (boundedInjectiveModelDerivedPlusIso G u).hom)
          :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ a)
        ((HP n).map_comp ((QD).map (α.mapCochainComplexPlus.app J))
          ((boundedInjectiveModelDerivedPlusIso G u).hom)).symm
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map
        ((boundedInjectiveModelDerivedPlusIso F u).hom ≫ α.rightDerivedFunctorPlus.app ((QC).obj
          K)) :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) ≫ (HP n).map a)
        ((boundedInjectiveModelDerivedPlusIso_coefficient F α u).symm)
    _ = _ := by
      simp only [Functor.map_comp]
      exact (Category.assoc _ _ _).symm

/-- The cohomology unit commutes with natural transformations between additive functors. -/
@[reassoc]
theorem rightDerivedPlusCohomologyUnit_coefficient
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (K : CochainComplex.Plus C) (n : ℤ) :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app K.obj) n ≫
        rightDerivedPlusCohomologyUnit G K n =
      rightDerivedPlusCohomologyUnit F K n ≫
        (HP n).map (α.rightDerivedFunctorPlus.app ((QC).obj K)) := by
  let e := DerivedCategory.homologyFunctorFactors.{wD, vD, uD} D n
  change homologyMap ((α.mapHomologicalComplex (.up ℤ)).app K.obj) n ≫
      (e.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
        (HP n).map (G.rightDerivedFunctorPlusUnit.app K)) =
    (e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
      (HP n).map (F.rightDerivedFunctorPlusUnit.app K)) ≫
        (HP n).map (α.rightDerivedFunctorPlus.app ((QC).obj K))
  have he : homologyMap ((α.mapHomologicalComplex (.up ℤ)).app K.obj) n ≫
      (e.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
        (HP n).map (G.rightDerivedFunctorPlusUnit.app K)) =
    e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
      (HP n).map ((QD).map (α.mapCochainComplexPlus.app K)) ≫
        (HP n).map (G.rightDerivedFunctorPlusUnit.app K) := by
    have hn := e.inv.naturality ((α.mapHomologicalComplex (.up ℤ)).app K.obj)
    change homologyMap ((α.mapHomologicalComplex (.up ℤ)).app K.obj) n ≫ e.inv.app
      ((G.mapHomologicalComplex (.up ℤ)).obj K.obj) =
      e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ (HP n).map ((QD).map
        (α.mapCochainComplexPlus.app K)) at hn
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun a => a ≫ (HP n).map (G.rightDerivedFunctorPlusUnit.app K)) hn)).trans
        (Category.assoc _ _ _)
  rw [he]
  calc
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ (HP n).map
        ((QD).map (α.mapCochainComplexPlus.app K) ≫ G.rightDerivedFunctorPlusUnit.app K) :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ a)
        ((HP n).map_comp ((QD).map (α.mapCochainComplexPlus.app K))
          (G.rightDerivedFunctorPlusUnit.app K)).symm
    _ = e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ (HP n).map
        (F.rightDerivedFunctorPlusUnit.app K ≫ α.rightDerivedFunctorPlus.app ((QC).obj K)) :=
      congrArg (fun a => e.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ (HP n).map a)
        ((α.rightDerivedFunctorPlus_fac_app K).symm)
    _ = _ := by
      simp only [Functor.map_comp]
      exact (Category.assoc _ _ _).symm

end CategoryTheory.Functor
