/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.MapSingleShiftCoherence
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# The original homotopy singleton map respects shifts

The actual singleton comparison underlying the bounded source chart is
the native homotopy factorization followed by the class of the termwise
singleton comparison. Shifted-map naturality transports the physical
singleton square through that same quotient factorization.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The explicit map underlying the retained homotopy singleton chart
commutes with the actual shifted singleton map. -/
theorem mapHomotopySingle_shift_coherence (m a b : ℤ) (hab : m + a = b) (X : C) :
    ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app
        ((CochainComplex.singleFunctor C a).obj X) ≫
      (HomotopyCategory.quotient D (.up ℤ)).map
        ((singleMapHomologicalComplex F (.up ℤ) a).hom.app X)) ≫
      ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X) =
      ShiftedHom.map (((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X)
        (F.mapHomotopyCategory (.up ℤ)) ≫
        ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app
          ((CochainComplex.singleFunctor C b).obj X) ≫
        (HomotopyCategory.quotient D (.up ℤ)).map
          ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X))⟦m⟧' := by
  let QC := HomotopyCategory.quotient C (.up ℤ)
  let QD := HomotopyCategory.quotient D (.up ℤ)
  let FC := F.mapHomologicalComplex (.up ℤ)
  let FH := F.mapHomotopyCategory (.up ℤ)
  let Ka := (CochainComplex.singleFunctor C a).obj X
  let Kb := (CochainComplex.singleFunctor C b).obj X
  let s := ((CochainComplex.singleFunctors C).shiftIso m a b hab).inv.app X
  let t := ((CochainComplex.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X)
  let γa := (singleMapHomologicalComplex F (.up ℤ) a).hom.app X
  let γb := (singleMapHomologicalComplex F (.up ℤ) b).hom.app X
  let e := F.mapHomotopyCategoryFactors (.up ℤ)
  have hc : ((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X =
      ShiftedHom.map s QC := by
    simp [HomotopyCategory.singleFunctors, SingleFunctors.postcomp, ShiftedHom.map, s, QC]
  have hd : ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X) =
      ShiftedHom.map t QD := by
    simp [HomotopyCategory.singleFunctors, SingleFunctors.postcomp, ShiftedHom.map, t, QD]
  have hγ : γa ≫ t = ShiftedHom.map s FC ≫ γb⟦m⟧' := by
    let S := (CochainComplex.singleFunctors C).postcomp FC
    have h : (S.shiftIso m a b hab).hom.app X ≫ γa =
        γb⟦m⟧' ≫ ((CochainComplex.singleFunctors D).shiftIso m a b hab).hom.app (F.obj X) := by
      simpa only [S, FC, γa, γb, SingleFunctors.postcomp_shiftIso_hom_app] using
        F.mapSingle_shift_coherence m a b hab X
    have hi : (S.shiftIso m a b hab).inv.app X ≫ γb⟦m⟧' = γa ≫ t := by
      apply (cancel_epi ((S.shiftIso m a b hab).hom.app X)).1
      simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Category.id_comp]
      rw [reassoc_of% h, Iso.hom_inv_id_app, Category.comp_id]
    have hs : (S.shiftIso m a b hab).inv.app X = ShiftedHom.map s FC := by
      simp [S, SingleFunctors.postcomp, ShiftedHom.map, s]
    simpa only [hs] using hi.symm
  have hn : ShiftedHom.map s (QC ⋙ FH) ≫ (e.hom.app Kb)⟦m⟧' =
      e.hom.app Ka ≫ ShiftedHom.map s (FC ⋙ QD) := by
    simpa only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] using
      ShiftedHom.map_naturality s e.hom
  have ht : QD.map γa ≫ ShiftedHom.map t QD =
      ShiftedHom.map s (FC ⋙ QD) ≫ (QD.map γb)⟦m⟧' := by
    simp only [ShiftedHom.map, Functor.comp_map,
      Functor.commShiftIso_comp_hom_app, Functor.map_comp, Category.assoc]
    rw [← QD.map_comp_assoc, hγ, QD.map_comp_assoc, QD.commShiftIso_hom_naturality]
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  change (e.hom.app Ka ≫ QD.map γa) ≫
    ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X) =
    ShiftedHom.map (((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X) FH ≫
      (e.hom.app Kb ≫ QD.map γb)⟦m⟧'
  simp only [hc, hd, ← ShiftedHom.comp_map, Functor.map_comp, Category.assoc]
  rw [ht, ← reassoc_of% hn]

end CategoryTheory.Functor
