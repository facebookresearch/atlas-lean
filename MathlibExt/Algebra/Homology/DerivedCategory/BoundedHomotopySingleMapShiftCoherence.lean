/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.HomotopySingleMapShiftCoherence
public import MathlibExt.CategoryTheory.Shift.SingleFunctorsLiftInverse

/-!
# The actual bounded-homotopy source singleton map respects shifts

The original bounded singleton comparison is the fully faithful preimage
of the native homotopy singleton comparison. Its shift square is lifted
through the original bounded inclusion, using the native singleton lift
and the exact termwise-functor factorization.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor HomologicalComplex

universe uC vC uD vD

private theorem homotopySingleShift_map_ι
    {C : Type uC} [Category.{vC} C] [Abelian C]
    (m a b : ℤ) (hab : m + a = b) (X : C) :
    ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso m a b hab).inv.app X)
        (HomotopyCategory.Plus.ι C) =
      ((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X := by
  simpa only [HomotopyCategory.Plus.singleFunctorCompιIso, Iso.refl_hom,
    Iso.refl_inv, Functor.map_id, Category.id_comp, Category.comp_id] using
    SingleFunctors.map_lift_shiftIso_inv_app (HomotopyCategory.singleFunctors C)
      (HomotopyCategory.Plus.ι C) (fun n => HomotopyCategory.Plus.singleFunctor C n)
      (fun n => HomotopyCategory.Plus.singleFunctorCompιIso C n) m a b hab X

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The actual fully faithful preimage of the native singleton map is
compatible with the original bounded singleton shifts. -/
theorem mapBoundedHomotopySingle_shift_coherence (m a b : ℤ) (hab : m + a = b) (X : C) :
    let E : ∀ n : ℤ,
        (F.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.singleFunctor C n).obj X) ≅
          (HomotopyCategory.singleFunctor D n).obj (F.obj X) :=
      fun n => (F.mapHomotopyCategoryFactors (.up ℤ)).app
        ((CochainComplex.singleFunctor C n).obj X) ≪≫
        (HomotopyCategory.quotient D (.up ℤ)).mapIso
          ((singleMapHomologicalComplex F (.up ℤ) n).app X)
    let p : ∀ n : ℤ,
        F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C n).obj X) ≅
          (HomotopyCategory.Plus.singleFunctor D n).obj (F.obj X) :=
      fun n => (HomotopyCategory.Plus.ι D).preimageIso (E n)
    (p a).hom ≫ ((HomotopyCategory.Plus.singleFunctors D).shiftIso m a b hab).inv.app
        (F.obj X) =
      ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso m a b hab).inv.app X)
        F.mapHomotopyCategoryPlus ≫ (p b).hom⟦m⟧' := by
  dsimp only
  let E : ∀ n : ℤ,
      (F.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.singleFunctor C n).obj X) ≅
        (HomotopyCategory.singleFunctor D n).obj (F.obj X) :=
    fun n => (F.mapHomotopyCategoryFactors (.up ℤ)).app
      ((CochainComplex.singleFunctor C n).obj X) ≪≫
      (HomotopyCategory.quotient D (.up ℤ)).mapIso
        ((singleMapHomologicalComplex F (.up ℤ) n).app X)
  let p : ∀ n : ℤ,
      F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C n).obj X) ≅
        (HomotopyCategory.Plus.singleFunctor D n).obj (F.obj X) :=
    fun n => (HomotopyCategory.Plus.ι D).preimageIso (E n)
  let s := ((HomotopyCategory.Plus.singleFunctors C).shiftIso m a b hab).inv.app X
  let t := ((HomotopyCategory.Plus.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X)
  let IC := HomotopyCategory.Plus.ι C
  let ID := HomotopyCategory.Plus.ι D
  have hp (n : ℤ) : ID.map (p n).hom = (E n).hom := by
    change ID.map (ID.preimage (E n).hom) = (E n).hom
    exact ID.map_preimage _
  have hf : ShiftedHom.map (ShiftedHom.map s F.mapHomotopyCategoryPlus) ID =
      ShiftedHom.map (ShiftedHom.map s IC) (F.mapHomotopyCategory (.up ℤ)) := by
    rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
    simpa only [mapHomotopyCategoryPlusCompι, ShiftedHom.mk₀_comp,
      ShiftedHom.comp_mk₀, Functor.map_id, Category.id_comp, Category.comp_id] using
      ShiftedHom.map_naturality_1 s F.mapHomotopyCategoryPlusCompι
  have h : ID.map (p a).hom ≫ ShiftedHom.map t ID =
      ShiftedHom.map (ShiftedHom.map s F.mapHomotopyCategoryPlus) ID ≫
        (ID.map (p b).hom)⟦m⟧' := by
    rw [hp a, hp b, hf]
    rw [show ShiftedHom.map t ID =
      ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X) from
      homotopySingleShift_map_ι m a b hab (F.obj X)]
    rw [show ShiftedHom.map s IC =
      ((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X from
      homotopySingleShift_map_ι m a b hab X]
    simpa only [E, Iso.trans_hom, Functor.mapIso_hom] using
      F.mapHomotopySingle_shift_coherence m a b hab X
  change (p a).hom ≫ t = ShiftedHom.map s F.mapHomotopyCategoryPlus ≫ (p b).hom⟦m⟧'
  apply ID.map_injective
  apply (cancel_mono ((ID.commShiftIso m).hom.app
    ((HomotopyCategory.Plus.singleFunctor D b).obj (F.obj X)))).1
  change ShiftedHom.map ((p a).hom ≫ t) ID =
    ShiftedHom.map (ShiftedHom.map s F.mapHomotopyCategoryPlus ≫ (p b).hom⟦m⟧') ID
  simpa only [ShiftedHom.map, Functor.map_comp, Category.assoc,
    ID.commShiftIso_hom_naturality] using h

end CategoryTheory.Functor
