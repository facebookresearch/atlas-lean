/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Tricategory.BraidedDeloop.Data
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.Comp

/-!
# External consumer tests for Data HEq bridges

These tests validate import-boundary conversion via the aggregate endpoint API:
each public hom-level HEq bridge yields an ordinary transported equality through
`CategoryTheory.conj_eqToHom_iff_heq`, with endpoint equalities proved directly
from the public aggregate projections. The two whole-Iso consumers show the
public whole-Iso HEq bridges feed the generic `squareTensorRight_heq'`/
`squareTensorLeft_heq'` transport from outside `Data.lean`.
-/

namespace MathlibExtTest.BraidedDeloopDataTests

open CategoryTheory MonoidalCategory Bicategory
open TricategoryStruct TricategoryData

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

-- Associator bridge as transported equality.
example (a b c d : BraidedDeloop C) (f f' : a ⟶ b) (g g' : b ⟶ c) (h h' : c ⟶ d)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃).hom =
      eqToHom (BraidedDeloop.assocNat_src_eq C a b c d f f' g g' h h' u₁ u₂ u₃) ≫
        ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃)).hom ≫
          (MonoidalCategory.associator u₁ u₂ u₃).hom ≫
          (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).inv) ≫
        eqToHom (BraidedDeloop.assocNat_tgt_eq C a b c d f f' g g' h h' u₁ u₂ u₃).symm := by
  exact (CategoryTheory.conj_eqToHom_iff_heq
    (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃).hom
    ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃)).hom ≫
      (MonoidalCategory.associator u₁ u₂ u₃).hom ≫
      (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).inv)
    (BraidedDeloop.assocNat_src_eq C a b c d f f' g g' h h' u₁ u₂ u₃)
    (BraidedDeloop.assocNat_tgt_eq C a b c d f f' g g' h h' u₁ u₂ u₃)).mpr
    (BraidedDeloop.assocNat_hom_heq C a b c d f f' g g' h h' u₁ u₂ u₃)

-- Left-unitor bridge as transported equality.
example (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    (TricategoryData.lUnitNat (B := BraidedDeloop C) u).hom =
      eqToHom (BraidedDeloop.lUnitNat_src_eq C a b f f' u) ≫
        (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom ≫
        eqToHom (BraidedDeloop.lUnitNat_tgt_eq C a b f f' u).symm := by
  exact (CategoryTheory.conj_eqToHom_iff_heq
    (TricategoryData.lUnitNat (B := BraidedDeloop C) u).hom
    (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)).hom
    (BraidedDeloop.lUnitNat_src_eq C a b f f' u)
    (BraidedDeloop.lUnitNat_tgt_eq C a b f f' u)).mpr
    (BraidedDeloop.lUnitNat_hom_heq C a b f f' u)

-- Inverse right-unitor bridge as transported equality.
example (a b : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f') :
    (TricategoryData.rUnitInvNat (B := BraidedDeloop C) u).hom =
      eqToHom (BraidedDeloop.rUnitInvNat_src_eq C a b f f' u) ≫
        (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv ≫
        eqToHom (BraidedDeloop.rUnitInvNat_tgt_eq C a b f f' u).symm := by
  exact (CategoryTheory.conj_eqToHom_iff_heq
    (TricategoryData.rUnitInvNat (B := BraidedDeloop C) u).hom
    (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).inv
    (BraidedDeloop.rUnitInvNat_src_eq C a b f f' u)
    (BraidedDeloop.rUnitInvNat_tgt_eq C a b f f' u)).mpr
    (BraidedDeloop.rUnitInvNat_hom_heq C a b f f' u)

-- Whole-Iso right-tensor consumer via `lUnitNat_heq`.
example (a b c : BraidedDeloop C) (f f' : a ⟶ b) (u : f ⟶ f')
    (x y : b ⟶ c) (w : x ⟶ y) :
    HEq (TricategoryStruct.squareTensorRight
      (m := 𝟙 a ≫ f) (n := f) (m' := 𝟙 a ≫ f') (n' := f')
      (p := (𝟙 a ◁ₜ u)) (q := TricategoryData.lUnit₂ (B := BraidedDeloop C) f')
      (p' := TricategoryData.lUnit₂ (B := BraidedDeloop C) f) (q' := u)
      (TricategoryData.lUnitNat (B := BraidedDeloop C) u) (x := x) (y := y) w)
      (TricategoryStruct.squareTensorRight
      (m := 𝟙 a ≫ f) (n := f) (m' := 𝟙 a ≫ f') (n' := f')
      (p := (𝟙 a ◁ₜ u)) (q := (𝟙_ C : C))
      (p' := (𝟙_ C : C)) (q' := u)
      (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u)) (x := x) (y := y) w) := by
  exact TricategoryStruct.squareTensorRight_heq'
    (m := 𝟙 a ≫ f) (n := f) (m' := 𝟙 a ≫ f') (n' := f')
    (p := (𝟙 a ◁ₜ u)) (q := TricategoryData.lUnit₂ (B := BraidedDeloop C) f')
    (Q := (𝟙_ C : C)) (p' := TricategoryData.lUnit₂ (B := BraidedDeloop C) f)
    (P' := (𝟙_ C : C)) (q' := u) (X := x) (Y := y)
    (BraidedDeloop.lUnit₂_eq C a b f')
    (BraidedDeloop.lUnit₂_eq C a b f)
    (TricategoryData.lUnitNat (B := BraidedDeloop C) u)
    (MonoidalCategory.rightUnitor ((𝟙_ C : C) ⊗ u))
    (BraidedDeloop.lUnitNat_heq C a b f f' u)
    w

-- Whole-Iso left-tensor consumer via `rUnitInvNat_heq`.
example (a b c : BraidedDeloop C) (f f' : b ⟶ c) (u : f ⟶ f')
    (x y : a ⟶ b) (w : x ⟶ y) :
    HEq (TricategoryStruct.squareTensorLeft (x := x) (y := y) w
      (m := f) (n := f ≫ 𝟙 c) (m' := f') (n' := f' ≫ 𝟙 c)
      (p := u) (q := TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f')
      (p' := TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f)
      (q' := (u ▷ₜ 𝟙 c))
      (TricategoryData.rUnitInvNat (B := BraidedDeloop C) u))
      (TricategoryStruct.squareTensorLeft (x := x) (y := y) w
      (m := f) (n := f ≫ 𝟙 c) (m' := f') (n' := f' ≫ 𝟙 c)
      (p := u) (q := (𝟙_ C : C))
      (p' := (𝟙_ C : C)) (q' := (u ▷ₜ 𝟙 c))
      (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).symm) := by
  exact TricategoryStruct.squareTensorLeft_heq' (X := x) (Y := y) w
    (m := f) (n := f ≫ 𝟙 c) (m' := f') (n' := f' ≫ 𝟙 c)
    (p := u) (q := TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f')
    (Q := (𝟙_ C : C)) (p' := TricategoryData.rUnit₂Inv (B := BraidedDeloop C) f)
    (P' := (𝟙_ C : C)) (q' := (u ▷ₜ 𝟙 c))
    (BraidedDeloop.rUnit₂Inv_eq C b c f')
    (BraidedDeloop.rUnit₂Inv_eq C b c f)
    (TricategoryData.rUnitInvNat (B := BraidedDeloop C) u)
    (MonoidalCategory.leftUnitor (u ⊗ (𝟙_ C : C))).symm
    (BraidedDeloop.rUnitInvNat_heq C b c f f' u)

-- Aggregate pentagon-target bridge with explicit sealed-endpoint target.
-- Guards the public `pentTgtNat_heq` endpoint against field-level sealing regressions.
example (a b c d e : BraidedDeloop C) (f f' : a ⟶ b) (g g' : b ⟶ c)
    (h h' : c ⟶ d) (i i' : d ⟶ e)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (TricategoryData.pentTgtNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄) =
      (𝟙
          (TricategoryStruct.tensor₂
            (TricategoryStruct.tensor₂
              (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄ ≫
            TricategoryData.pentTgt f' g' h' i') ⊗≫
        Bicategory.whiskerRight
          (eqToHom (BraidedDeloop.assocNat_src_eq C a c d e (f ≫ g) (f' ≫ g') h h' i i'
            (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄) ≫
            ((MonoidalCategory.rightUnitor (((TricategoryStruct.tensor₂ u₁ u₂) ⊗ u₃) ⊗ u₄)).hom ≫
              (MonoidalCategory.associator (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).hom ≫
              (MonoidalCategory.leftUnitor ((TricategoryStruct.tensor₂ u₁ u₂) ⊗ (u₃ ⊗ u₄))).inv) ≫
            eqToHom (BraidedDeloop.assocNat_tgt_eq C a c d e (f ≫ g) (f' ≫ g') h h' i i'
              (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).symm)
          (TricategoryData.assoc₂ (B := BraidedDeloop C) f' g' (h' ≫ i')) ⊗≫
        Bicategory.whiskerLeft
          (TricategoryData.assoc₂ (B := BraidedDeloop C) (f ≫ g) h i)
          (eqToHom (BraidedDeloop.assocNat_src_eq C a b c e f f' g g' (h ≫ i) (h' ≫ i')
            u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)) ≫
            ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ (TricategoryStruct.tensor₂ u₃ u₄))).hom ≫
              (MonoidalCategory.associator u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)).hom ≫
              (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ (TricategoryStruct.tensor₂ u₃ u₄)))).inv) ≫
            eqToHom (BraidedDeloop.assocNat_tgt_eq C a b c e f f' g g' (h ≫ i) (h' ≫ i')
              u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)).symm) ⊗≫
        𝟙
          (TricategoryData.pentTgt f g h i ≫
            TricategoryStruct.tensor₂ u₁
              (TricategoryStruct.tensor₂ u₂
                (TricategoryStruct.tensor₂ u₃ u₄)))) := by
  exact eq_of_heq
    (BraidedDeloop.pentTgtNat_heq C a b c d e f f' g g' h h' i i' u₁ u₂ u₃ u₄)

-- Aggregate pentagon-source bridge with explicit sealed-endpoint target.
-- Guards the public `pentSrcNat_heq` endpoint against field-level sealing regressions.
example (a b c d e : BraidedDeloop C) (f f' : a ⟶ b) (g g' : b ⟶ c)
    (h h' : c ⟶ d) (i i' : d ⟶ e)
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (TricategoryData.pentSrcNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄) =
      (𝟙
          (TricategoryStruct.tensor₂
            (TricategoryStruct.tensor₂
              (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄ ≫
            TricategoryData.pentSrc f' g' h' i') ⊗≫
        Bicategory.whiskerRight
          ((eqToHom (by rw [BraidedDeloop.assoc₂_eq C a b c d f' g' h']; rfl) ≫
            (TricategoryStruct.squareTensorRight
              (MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃) ≪≫
                MonoidalCategory.associator u₁ u₂ u₃ ≪≫
                (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).symm) u₄).hom ≫
            eqToHom (by rw [BraidedDeloop.assoc₂_eq C a b c d f g h]; rfl)) :
            TricategoryStruct.tensor₂
                (TricategoryStruct.tensor₂
                  (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄ ≫
              TricategoryStruct.whiskerRight₂
                  (TricategoryData.assoc₂ (B := BraidedDeloop C)
                    f' g' h') i' ⟶
              TricategoryStruct.whiskerRight₂
                  (TricategoryData.assoc₂ (B := BraidedDeloop C)
                    f g h) i ≫
                TricategoryStruct.tensor₂
                  (TricategoryStruct.tensor₂ u₁
                    (TricategoryStruct.tensor₂ u₂ u₃)) u₄)
          (TricategoryData.assoc₂ (B := BraidedDeloop C) f' (g' ≫ h') i' ≫
            TricategoryStruct.whiskerLeft₂ f'
              (TricategoryData.assoc₂ (B := BraidedDeloop C)
                g' h' i')) ⊗≫
        Bicategory.whiskerLeft
          (TricategoryStruct.whiskerRight₂
            (TricategoryData.assoc₂ (B := BraidedDeloop C) f g h) i)
          (Bicategory.whiskerRight
            ((eqToHom (BraidedDeloop.assocNat_src_eq C a b d e f f' (g ≫ h) (g' ≫ h') i i'
              u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄) ≫
              ((MonoidalCategory.rightUnitor ((u₁ ⊗ (TricategoryStruct.tensor₂ u₂ u₃)) ⊗ u₄)).hom ≫
                (MonoidalCategory.associator u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄).hom ≫
                (MonoidalCategory.leftUnitor (u₁ ⊗ ((TricategoryStruct.tensor₂ u₂ u₃) ⊗ u₄))).inv) ≫
              eqToHom (BraidedDeloop.assocNat_tgt_eq C a b d e f f' (g ≫ h) (g' ≫ h') i i'
                u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄).symm) :
              TricategoryStruct.tensor₂
                  (TricategoryStruct.tensor₂ u₁
                    (TricategoryStruct.tensor₂ u₂ u₃)) u₄ ≫
                TricategoryData.assoc₂ (B := BraidedDeloop C)
                  f' (g' ≫ h') i' ⟶
                TricategoryData.assoc₂ (B := BraidedDeloop C)
                  f (g ≫ h) i ≫
                TricategoryStruct.tensor₂ u₁
                  (TricategoryStruct.tensor₂
                    (TricategoryStruct.tensor₂ u₂ u₃) u₄))
            (TricategoryStruct.whiskerLeft₂ f'
              (TricategoryData.assoc₂ (B := BraidedDeloop C)
                g' h' i'))) ⊗≫
        Bicategory.whiskerLeft
          (TricategoryStruct.whiskerRight₂
            (TricategoryData.assoc₂ (B := BraidedDeloop C) f g h) i ≫
            TricategoryData.assoc₂ (B := BraidedDeloop C)
              f (g ≫ h) i)
          ((eqToHom (by rw [BraidedDeloop.assoc₂_eq C b c d e g' h' i']; rfl) ≫
              (TricategoryStruct.squareTensorLeft u₁
                (MonoidalCategory.rightUnitor ((u₂ ⊗ u₃) ⊗ u₄) ≪≫
                  MonoidalCategory.associator u₂ u₃ u₄ ≪≫
                  (MonoidalCategory.leftUnitor
                    (u₂ ⊗ (u₃ ⊗ u₄))).symm)).hom ≫
              eqToHom (by rw [BraidedDeloop.assoc₂_eq C b c d e g h i]; rfl)) :
            TricategoryStruct.tensor₂ u₁
                (TricategoryStruct.tensor₂
                  (TricategoryStruct.tensor₂ u₂ u₃) u₄) ≫
                TricategoryStruct.whiskerLeft₂ f'
                  (TricategoryData.assoc₂ (B := BraidedDeloop C)
                    g' h' i') ⟶
              TricategoryStruct.whiskerLeft₂ f
                  (TricategoryData.assoc₂ (B := BraidedDeloop C)
                    g h i) ≫
                TricategoryStruct.tensor₂ u₁
                  (TricategoryStruct.tensor₂ u₂
                    (TricategoryStruct.tensor₂ u₃ u₄))) ⊗≫
        𝟙
          (TricategoryData.pentSrc f g h i ≫
            TricategoryStruct.tensor₂ u₁
              (TricategoryStruct.tensor₂ u₂
                (TricategoryStruct.tensor₂ u₃ u₄)))) := by
  exact eq_of_heq
    (BraidedDeloop.pentSrcNat_heq C a b c d e f f' g g' h h' i i' u₁ u₂ u₃ u₄)

end MathlibExtTest.BraidedDeloopDataTests
