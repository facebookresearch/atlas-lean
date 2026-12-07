/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideCoverCospanMap
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Overlapping selections of cubic-zero pairs under simultaneous reduction of the factors
and the base. Even the empty family retains the reduced base tuple. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWideCoverCospanMapTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev T := 𝟙_ Type
private abbrev D (R : Type) [CommRing R] := higherInfinitesimalsTuple R 2 2

private def internal {m n : ℕ} (h : n ∣ m) :
    CommRingObjCat.mk (ZMod m : Type) ⟶ CommRingObjCat.mk (ZMod n : Type) where
  hom := ↾ZMod.castHom h (ZMod n)
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ (ZMod.castHom h (ZMod n)).map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ (ZMod.castHom h (ZMod n)).map_add p.1 p.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ (ZMod.castHom h (ZMod n)).map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ (ZMod.castHom h (ZMod n)).map_mul p.1 p.2) }

private abbrev f (J : Type) (_ : J) := internal (by decide : 64 ∣ 4096)
private abbrev g (J : Type) (_ : J) := internal (by decide : 32 ∣ 2048)
private abbrev alpha {J : Type} (_ : J) := internal (by decide : 2048 ∣ 4096)
private abbrev beta := internal (by decide : 32 ∣ 64)

private theorem commute {J : Type} (j : J) : alpha j ≫ g J j = f J j ≫ beta := by
  apply CommRingObjCat.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  let h1 := (ZMod.castHom (by decide : 32 ∣ 2048) (ZMod 32)).comp
    (ZMod.castHom (by decide : 2048 ∣ 4096) (ZMod 2048))
  let h2 := (ZMod.castHom (by decide : 32 ∣ 64) (ZMod 32)).comp
    (ZMod.castHom (by decide : 64 ∣ 4096) (ZMod 64))
  exact DFunLike.congr_fun (RingHom.ext_zmod h1 h2) x

private abbrev src (J : Type) : WidePullbackCone (fun j ↦ map 2 2 (f J j)) := limit.cone _
private abbrev dst (J : Type) : WidePullbackCone (fun j ↦ map 2 2 (g J j)) := limit.cone _
private abbrev srcLimit (J : Type) : IsLimit (src J) := limit.isLimit _
private abbrev dstLimit (J : Type) : IsLimit (dst J) := limit.isLimit _

private def point {R : Type} [CommRing R] (a : Fin 2 → R)
    (ha : ∀ i j k, a i * a j * a k = 0) : T ⟶ D R :=
  lift R 2 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ha (word 0) (word 1) (word 2)))

private theorem point_coord {R : Type} [CommRing R] (a : Fin 2 → R)
    (ha : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    (point a ha ≫ coord R 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord R 2 2 _ _ j) PUnit.unit

private def values : Fin 3 → Fin 2 → ZMod 4096 := ![![16, 32], ![80, 96], ![144, 32]]
private def baseValues : Fin 2 → ZMod 64 := ![16, 32]
private theorem cubic (j : Fin 3) : ∀ i l k, values j i * values j l * values j k = 0 :=
  (by decide : ∀ j i l k, values j i * values j l * values j k = 0) j
private theorem cubicBase : ∀ i j k, baseValues i * baseValues j * baseValues k = 0 := by decide
private theorem reduce : ∀ j i, (ZMod.castHom (by decide : 64 ∣ 4096) (ZMod 64)) (values j i) =
    baseValues i := by decide
private abbrev basePoint := point baseValues cubicBase
private abbrev factorPoint (j : Fin 3) := point (values j) (cubic j)

private theorem factor_base (j : Fin 3) : factorPoint j ≫ map 2 2 (f (Fin 3) j) = basePoint := by
  apply hom_ext (ZMod 64 : Type) 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Category.assoc, map_coord, ← Category.assoc]
  change (ZMod.castHom (by decide : 64 ∣ 4096) (ZMod 64))
    ((factorPoint j ≫ coord (ZMod 4096 : Type) 2 2 i) PUnit.unit) = _
  rw [point_coord, point_coord]
  exact reduce j i

private def input {J : Type} (label : J → Fin 3) : T ⟶ (src J).pt :=
  WidePullbackCone.IsLimit.lift (srcLimit J) basePoint (fun j ↦ factorPoint (label j))
    (fun j ↦ factor_base (label j))

private theorem input_base {J : Type} (label : J → Fin 3) :
    input label ≫ (src J).base = basePoint := WidePullbackCone.IsLimit.lift_base (srcLimit J) _ _ _
private theorem input_π {J : Type} (label : J → Fin 3) (j : J) :
    input label ≫ (src J).π j = factorPoint (label j) :=
  WidePullbackCone.IsLimit.lift_π (srcLimit J) _ _ _ j

private def blocks (j : Fin 3) : Set (Fin 3) := {i | i ≠ j}
private abbrev block (j : Fin 3) := src (blocks j)
private abbrev block' (j : Fin 3) := dst (blocks j)
private abbrev inter (i j : Fin 3) := src ↥(blocks i ∩ blocks j)
private abbrev inter' (i j : Fin 3) := dst ↥(blocks i ∩ blocks j)
private abbrev interLimit (i j : Fin 3) := srcLimit ↥(blocks i ∩ blocks j)
private abbrev interLimit' (i j : Fin 3) := dstLimit ↥(blocks i ∩ blocks j)
private abbrev blockLimit (j : Fin 3) := srcLimit (blocks j)
private abbrev blockLimit' (j : Fin 3) := dstLimit (blocks j)

private theorem cover : ∀ i, ∃ j, i ∈ blocks j := by
  intro i
  fin_cases i
  · exact ⟨1, by change (0 : Fin 3) ≠ 1; decide⟩
  · exact ⟨2, by change (1 : Fin 3) ≠ 2; decide⟩
  · exact ⟨0, by change (2 : Fin 3) ≠ 0; decide⟩

private def datum :
    WideTupleFactorFamilyData (f (Fin 3)) 2 2 blocks block inter interLimit T where
  base := basePoint
  point j := input (fun i : blocks j ↦ i.val)
  point_base j := input_base (fun i : blocks j ↦ i.val)
  point_overlap i j := by
    apply WidePullbackCone.IsLimit.hom_ext (interLimit i j)
    · simp only [Category.assoc, widePullbackTupleFactorMap_base]
      exact (input_base (fun l : blocks i ↦ l.val)).trans
        (input_base (fun l : blocks j ↦ l.val)).symm
    · intro l
      simp only [Category.assoc, widePullbackTupleFactorMap_π]
      exact (input_π (fun m : blocks i ↦ m.val) ⟨l.val, l.property.1⟩).trans
        (input_π (fun m : blocks j ↦ m.val) ⟨l.val, l.property.2⟩).symm

private abbrev targetEquiv := widePullbackTupleFactorFamilyEquiv (f := g (Fin 3))
  2 2 blocks block' inter' interLimit' cover (dst (Fin 3)) (dstLimit (Fin 3)) blockLimit' (T := T)
private def nativeMap {J : Type} (label : J → Fin 3) : (src J).pt ⟶ (dst J).pt :=
  WidePullbackCone.IsLimit.lift (dstLimit J) ((src J).base ≫ map 2 2 beta)
    (fun j ↦ (src J).π j ≫ map 2 2 (alpha (label j))) (fun j ↦ by
      rw [Category.assoc, ← map_comp]
      change (src J).π j ≫ map 2 2 (alpha (label j) ≫ g (Fin 3) (label j)) = _
      rw [commute, map_comp, ← Category.assoc, (src J).condition])

private abbrev totalMap := nativeMap (id : Fin 3 → Fin 3)
private abbrev moved := widePullbackTupleFactorFamilyMap 2 2 beta alpha commute blocks
  block block' inter inter' interLimit interLimit' blockLimit' datum

private theorem reducedFactor (j : Fin 3) (i : Fin 2) :
    ((factorPoint j ≫ map 2 2 (alpha j)) ≫ coord (ZMod 2048 : Type) 2 2 i) PUnit.unit =
      (ZMod.castHom (by decide : 2048 ∣ 4096) (ZMod 2048)) (values j i) := by
  rw [Category.assoc, map_coord, ← Category.assoc]
  change (ZMod.castHom (by decide : 2048 ∣ 4096) (ZMod 2048))
    ((factorPoint j ≫ coord (ZMod 4096 : Type) 2 2 i) PUnit.unit) = _
  rw [point_coord]

private def mixed (p : T ⟶ D (ZMod 2048)) : ZMod 2048 :=
  (p ≫ coord (ZMod 2048 : Type) 2 2 0) PUnit.unit *
    (p ≫ coord (ZMod 2048 : Type) 2 2 1) PUnit.unit

private theorem full_leg (j : Fin 3) (i : blocks j) :
    (targetEquiv (input id ≫ totalMap)).point j ≫ (block' j).π i =
      factorPoint i.val ≫ map 2 2 (alpha i.val) := by
  rw [widePullbackTupleFactorFamilyEquiv_point, Category.assoc,
    widePullbackTupleFactorMap_π, Category.assoc]
  have hm : totalMap ≫ (dst (Fin 3)).π i.val =
      (src (Fin 3)).π i.val ≫ map 2 2 (alpha i.val) :=
    WidePullbackCone.IsLimit.lift_π (dstLimit (Fin 3)) _ _ _ i.val
  rw [hm, ← Category.assoc, input_π]
  rfl

private theorem block_leg (j : Fin 3) (i : blocks j) :
    moved.point j ≫ (block' j).π i = factorPoint i.val ≫ map 2 2 (alpha i.val) := by
  change (input (fun l : blocks j ↦ l.val) ≫ nativeMap (fun l : blocks j ↦ l.val)) ≫
    (block' j).π i = _
  rw [Category.assoc]
  have hm : nativeMap (fun l : blocks j ↦ l.val) ≫ (block' j).π i =
      (block j).π i ≫ map 2 2 (alpha i.val) :=
    WidePullbackCone.IsLimit.lift_π (blockLimit' j) _ _ _ i
  rw [hm, ← Category.assoc, input_π]

private abbrev j0 : blocks 2 := ⟨0, by change (0 : Fin 3) ≠ 2; decide⟩
private abbrev j1 : blocks 2 := ⟨1, by change (1 : Fin 3) ≠ 2; decide⟩

private theorem mixed_read (j : Fin 3) : mixed (factorPoint j ≫ map 2 2 (alpha j)) =
    (ZMod.castHom (by decide : 2048 ∣ 4096) (ZMod 2048)) (values j 0) *
      (ZMod.castHom (by decide : 2048 ∣ 4096) (ZMod 2048)) (values j 1) := by
  unfold mixed
  rw [reducedFactor j 0, reducedFactor j 1]

-- The native total input is supplied separately from the compatible family.
example : mixed ((targetEquiv (input id ≫ totalMap)).point 2 ≫ (block' 2).π j0) = 512 ∧
    mixed ((targetEquiv (input id ≫ totalMap)).point 2 ≫ (block' 2).π j1) = 1536 := by
  rw [full_leg, full_leg]
  rw [mixed_read 0, mixed_read 1]
  decide

-- Compute from the supplied selected points, not from the naturality equality.
example : mixed (moved.point 2 ≫ (block' 2).π j0) = 512 ∧
    mixed (moved.point 2 ≫ (block' 2).π j1) = 1536 := by
  rw [block_leg, block_leg]
  rw [mixed_read 0, mixed_read 1]
  decide

private abbrev emptyBlocks (_ : Fin 0) : Set (Fin 0) := ∅
private abbrev emptyBlock (j : Fin 0) := src (emptyBlocks j)
private abbrev emptyBlock' (j : Fin 0) := dst (emptyBlocks j)
private abbrev emptyInter (i j : Fin 0) := src ↥(emptyBlocks i ∩ emptyBlocks j)
private abbrev emptyInter' (i j : Fin 0) := dst ↥(emptyBlocks i ∩ emptyBlocks j)
private abbrev emptyInterLimit (i j : Fin 0) := srcLimit ↥(emptyBlocks i ∩ emptyBlocks j)
private abbrev emptyInterLimit' (i j : Fin 0) := dstLimit ↥(emptyBlocks i ∩ emptyBlocks j)
private abbrev emptyBlockLimit' (j : Fin 0) := dstLimit (emptyBlocks j)
private def emptyData : WideTupleFactorFamilyData (f (Fin 0)) 2 2 emptyBlocks emptyBlock
    emptyInter emptyInterLimit T := ⟨basePoint, isEmptyElim, isEmptyElim, isEmptyElim⟩

private abbrev movedEmpty := widePullbackTupleFactorFamilyMap 2 2 beta alpha commute emptyBlocks
  emptyBlock emptyBlock' emptyInter emptyInter' emptyInterLimit emptyInterLimit'
  emptyBlockLimit' emptyData

example : (movedEmpty.base ≫ coord (ZMod 32 : Type) 2 2 0) PUnit.unit = 16 ∧
    (movedEmpty.base ≫ coord (ZMod 32 : Type) 2 2 1) PUnit.unit = 0 := by
  have h (i : Fin 2) : (movedEmpty.base ≫ coord (ZMod 32 : Type) 2 2 i) PUnit.unit =
      (ZMod.castHom (by decide : 32 ∣ 64) (ZMod 32)) (baseValues i) := by
    change ((basePoint ≫ map 2 2 beta) ≫ coord (ZMod 32 : Type) 2 2 i) PUnit.unit = _
    rw [Category.assoc, map_coord, ← Category.assoc]
    change (ZMod.castHom (by decide : 32 ∣ 64) (ZMod 32))
      ((basePoint ≫ coord (ZMod 64 : Type) 2 2 i) PUnit.unit) = _
    rw [point_coord]
  rw [h, h]
  decide

end HigherTupleWideCoverCospanMapTest
