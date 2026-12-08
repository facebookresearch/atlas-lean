/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.Algebra.Algebra.Prod
meta import Mathlib.Tactic.NormNum

/-! The common-augmentation product of dual numbers and the ordinary product have different
points: the binary-product comparison misses pairs with unequal scalar coordinates. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.ProductComparison

private abbrev W : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ 1
private abbrev P := productWeil W W
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private abbrev D := F.obj W
private abbrev O := Limits.prod D D
private abbrev fst : O ⟶ D := Limits.prod.fst
private abbrev snd : O ⟶ D := Limits.prod.snd

private def entry (a b : ℚ) : W.carrier := ULift.up (a, fun _ ↦ b)
private def common : P.carrier := ⟨(entry 3 5, entry 3 7), rfl⟩

private def coords (x y : W.carrier) : ℚ × ℚ × ℚ × ℚ :=
  (x.down.fst, x.down.snd 0, y.down.fst, y.down.snd 0)

example : coords ((F.map (productWeilFst W W)).hom common)
    ((F.map (productWeilSnd W W)).hom common) = (3, 5, 3, 7) ∧
    P.augmentation common = 3 := ⟨rfl, rfl⟩

private abbrev chosen : (W ⨯ W) ≅ P :=
  limit.isoLimitCone ⟨productWeilFan W W, productWeilIsLimit W W⟩

private def comparison : F.obj P ⟶ O := F.map chosen.inv ≫ prodComparison F W W

private theorem comparison_fst : comparison ≫ fst = F.map (productWeilFst W W) := by
  rw [comparison, Category.assoc, prodComparison_fst, ← F.map_comp]
  exact congrArg (fun f : P ⟶ W ↦ F.map f)
    (limit.isoLimitCone_inv_π _ (Discrete.mk WalkingPair.left))

private theorem comparison_snd : comparison ≫ snd = F.map (productWeilSnd W W) := by
  rw [comparison, Category.assoc, prodComparison_snd, ← F.map_comp]
  exact congrArg (fun f : P ⟶ W ↦ F.map f)
    (limit.isoLimitCone_inv_π _ (Discrete.mk WalkingPair.right))

private theorem comparison_fst_apply (x : P.carrier) :
    fst.hom (comparison.hom x) = (F.map (productWeilFst W W)).hom x :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom comparison_fst) x

private theorem comparison_snd_apply (x : P.carrier) :
    snd.hom (comparison.hom x) = (F.map (productWeilSnd W W)).hom x :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom comparison_snd) x

example : coords (fst.hom (comparison.hom common)) (snd.hom (comparison.hom common)) =
    (3, 5, 3, 7) := by
  rw [comparison_fst_apply, comparison_snd_apply]
  rfl

private abbrev Pair := CommAlgCat.of ℚ (W.carrier × W.carrier)
private abbrev pairFst : Pair ⟶ D := CommAlgCat.ofHom (AlgHom.fst ℚ W.carrier W.carrier)
private abbrev pairSnd : Pair ⟶ D := CommAlgCat.ofHom (AlgHom.snd ℚ W.carrier W.carrier)
private def ordinaryPair : Pair ⟶ O := Limits.prod.lift pairFst pairSnd

private def ordinaryPoint : O := ordinaryPair.hom (entry 3 5, entry 4 7)

private theorem ordinary_fst : fst.hom ordinaryPoint = entry 3 5 :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Limits.prod.lift_fst pairFst pairSnd))
    (entry 3 5, entry 4 7)

private theorem ordinary_snd : snd.hom ordinaryPoint = entry 4 7 :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Limits.prod.lift_snd pairFst pairSnd))
    (entry 3 5, entry 4 7)

example : coords (fst.hom ordinaryPoint) (snd.hom ordinaryPoint) = (3, 5, 4, 7) := by
  rw [ordinary_fst, ordinary_snd]
  rfl

private theorem misses_point : ordinaryPoint ∉ Set.range comparison.hom := by
  rintro ⟨x, hx⟩
  have hl := DFunLike.congr_fun (augmentation_comm (productWeilFst W W)) x
  have hr := DFunLike.congr_fun (augmentation_comm (productWeilSnd W W)) x
  change W.augmentation ((F.map (productWeilFst W W)).hom x) = P.augmentation x at hl
  change W.augmentation ((F.map (productWeilSnd W W)).hom x) = P.augmentation x at hr
  have hxL := (comparison_fst_apply x).symm.trans ((congrArg fst.hom hx).trans ordinary_fst)
  have hxR := (comparison_snd_apply x).symm.trans ((congrArg snd.hom hx).trans ordinary_snd)
  have h : W.augmentation (entry 3 5) = W.augmentation (entry 4 7) :=
    (congrArg W.augmentation hxL).symm.trans ((hl.trans hr.symm).trans
      (congrArg W.augmentation hxR))
  exact (by norm_num : (3 : ℚ) ≠ 4) h

-- The ordinary point is also missed by the comparison from the chosen augmented product.
example : ordinaryPoint ∉ Set.range (prodComparison F W W).hom := by
  rintro ⟨x, hx⟩
  apply misses_point
  refine ⟨(F.map chosen.hom).hom x, ?_⟩
  change ((F.map chosen.hom ≫ comparison).hom) x = _
  have hw : F.map chosen.hom ≫ comparison = prodComparison F W W := by
    rw [comparison, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]
  rw [hw, hx]

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.ProductComparison
