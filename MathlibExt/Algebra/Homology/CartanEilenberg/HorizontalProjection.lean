/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalHorizontalProjection
public import MathlibExt.Algebra.Homology.CartanEilenberg.ColumnZeroAugmentation
public import MathlibExt.Algebra.Homology.CartanEilenberg.TotalAugmentation

/-!
# The horizontal projection and Cartan--Eilenberg augmentation

The actual horizontal chain projection commutes with the original
row-homology and total augmentations of a Cartan--Eilenberg resolution.
The equality retains the original native degree-zero homology quotient.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

/-- The actual horizontal projection preserves the same total and row-homology augmentations. -/
@[reassoc]
lemma horizontalProjection_comp_rowHomologyAugmentation :
    P.bicomplex.horizontalProjection ≫ P.rowHomologyAugmentation 0 =
      P.totalAugmentation ≫ HomologicalComplex₂.zeroHomologyAugmentation L := by
  ext n
  cases n with
  | zero =>
      apply HomologicalComplex₂.total.hom_ext
      intro p q h
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst p q
      simp only [HomologicalComplex.comp_f, Category.assoc]
      rw [P.bicomplex.horizontalProjection_on_zero_row_assoc,
        P.ιTotal_comp_totalAugmentation_zero_assoc,
        P.rowHomologyAugmentation_f_zero,
        HomologicalComplex₂.zeroHomologyAugmentation_f_zero]
      exact (HomologicalComplex₂.zeroHomologyProjection_naturality P.termColumnZeroAugmentation).symm
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (L.homology 0)
        (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _

end HomologicalComplex.CartanEilenbergResolution
