/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.ColumnCollapse
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalMap

/-!
# Mapping the original Cartan–Eilenberg total augmentation

The mapped augmentation is the original total augmentation transported
by the native finite-total comparison. The comparison is checked on
each actual total summand: resolution degree zero retains the stored
term augmentation and every positive resolution degree is killed.
-/

@[expose] public noncomputable section

universe uC uD vC vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [HasProjectiveResolutions C]
  {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)
  (U : C ⥤ D) [U.Additive]

/-- The mapped total augmentation retains the original term augmentation on resolution degree zero. -/
@[reassoc]
lemma mapped_ιTotal_comp_totalAugmentation_zero (j : ℕ) :
    (mapBicomplex U P.bicomplex).ιTotal (.down ℕ) 0 j j (Nat.zero_add j) ≫
        (P.mappedTotalAugmentation U).f j =
      U.map (P.termColumnZeroAugmentation.f j) := by
  unfold mappedTotalAugmentation
  simp only [HomologicalComplex.comp_f]
  rw [← Category.assoc, ιTotal_totalFlipIso_f_inv,
    ComplexShape.σ_down_ℕ, Nat.zero_mul, pow_zero, one_smul,
    ιTotal_comp_totalAugmentationDownNat_zero]
  simp only [HomologicalComplex.singleObjXSelf, ChainComplex.single₀ObjXSelf,
    Iso.refl_hom, Category.comp_id, mappedFlippedAugmentation_f,
    ProjectiveResolution.mappedResolutionAugmentation_f_zero,
    termColumnZeroAugmentation_f]

/-- Every positive resolution degree is killed by the same mapped total augmentation. -/
@[reassoc]
lemma mapped_ιTotal_comp_totalAugmentation_succ (a j : ℕ) :
    (mapBicomplex U P.bicomplex).ιTotal (.down ℕ) (a + 1) j (a + 1 + j) rfl ≫
        (P.mappedTotalAugmentation U).f (a + 1 + j) = 0 := by
  have hz : ((P.mappedFlippedAugmentation U).f j).f (a + 1) = 0 := by
    rw [mappedFlippedAugmentation_f]
    simp only [ProjectiveResolution.mappedResolutionAugmentation,
      HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      ProjectiveResolution.π_f_succ, U.map_zero, zero_comp]
  unfold mappedTotalAugmentation
  simp only [HomologicalComplex.comp_f]
  rw [← Category.assoc, ιTotal_totalFlipIso_f_inv, Linear.units_smul_comp,
    ιTotal_comp_totalAugmentationDownNat, hz, zero_comp, zero_comp, smul_zero]

/-- The native mapped-total comparison identifies the actual mapped CE augmentation with the coefficient
functor applied to the original augmentation. -/
@[reassoc]
lemma firstQuadrantMapTotalIso_comp_mappedTotalAugmentation :
    (firstQuadrantMapTotalIso U P.bicomplex).hom ≫ P.mappedTotalAugmentation U =
      (U.mapHomologicalComplex (.down ℕ)).map P.totalAugmentation := by
  let e := firstQuadrantMapTotalIso U P.bicomplex
  let BU := mapBicomplex U P.bicomplex
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_epi (e.inv.f n)).1
  simp only [HomologicalComplex.comp_f, Category.assoc]
  have he : e.inv.f n ≫ e.hom.f n = 𝟙 _ :=
    HomologicalComplex.congr_hom e.inv_hom_id n
  rw [← Category.assoc, he, Category.id_comp]
  apply HomologicalComplex₂.total.hom_ext
  intro a j haj
  have hι : BU.ιTotal (.down ℕ) a j n haj ≫ e.inv.f n =
      U.map (P.bicomplex.ιTotal (.down ℕ) a j n haj) :=
    mapped_ιTotal_comp_firstQuadrantMapTotalXIso_inv U P.bicomplex a j n haj
  rw [← Category.assoc, hι, ← U.map_comp]
  cases a with
  | zero =>
      obtain rfl : n = j := by omega
      rw [mapped_ιTotal_comp_totalAugmentation_zero,
        P.ιTotal_comp_totalAugmentation_zero]
  | succ a =>
      obtain rfl : n = a + 1 + j := by omega
      rw [mapped_ιTotal_comp_totalAugmentation_succ,
        P.ιTotal_comp_totalAugmentation_succ, U.map_zero]

end HomologicalComplex.CartanEilenbergResolution
