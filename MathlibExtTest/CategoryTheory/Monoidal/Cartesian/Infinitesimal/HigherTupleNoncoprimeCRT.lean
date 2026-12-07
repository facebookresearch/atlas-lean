/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleNoncoprimeCRT
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Compatible cubic tuples modulo eight and twelve

The point `(6,18)` modulo `24` has residues `(6,2)` and `(6,6)`. A separately
supplied point of the pullback recombines to `(18,6)`. The valid tuple `(0,2)`
modulo `8` does not pair with `(6,6)` modulo `12`: they disagree modulo `4`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleNoncoprimeCRTTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev A := ZMod (Nat.lcm 8 12)
private abbrev B := ZMod (Nat.gcd 8 12)

private abbrev castLeft := ZMod.castHom (Nat.dvd_lcm_left 8 12) (ZMod 8)
private abbrev castRight := ZMod.castHom (Nat.dvd_lcm_right 8 12) (ZMod 12)
private abbrev gcdLeft := ZMod.castHom (Nat.gcd_dvd_left 8 12) B
private abbrev gcdRight := ZMod.castHom (Nat.gcd_dvd_right 8 12) B

local notation "ringMap[" X "," Y "," f "]" =>
  (CommRingObjCat.Hom.mk (↾f) : CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y)

private abbrev left := map 2 2 ringMap[ZMod 8,B,gcdLeft]
private abbrev right := map 2 2 ringMap[ZMod 12,B,gcdRight]
private abbrev resLeft := map 2 2 ringMap[A,ZMod 8,castLeft]
private abbrev resRight := map 2 2 ringMap[A,ZMod 12,castRight]
private abbrev e : D A ≅ pullback left right := noncoprimeCRTHigherTupleIso 8 12 2 2

private def point {S : Type} [CommRing S] (a : Fin 2 → S) (h : ∀ i j k, a i * a j * a k = 0) :
    T ⟶ D S := lift S 2 2 (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.ext_apply fun _ ↦ h (w 0) (w 1) (w 2))

private theorem point_read {S : Type} [CommRing S] (a : Fin 2 → S)
    (h : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    (point a h ≫ coord S 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ j) PUnit.unit

private theorem map_read {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (x : T ⟶ D S) (j : Fin 2) :
    (x ≫ map 2 2 ringMap[S,S',f] ≫ coord S' 2 2 j) PUnit.unit =
      f ((x ≫ coord S 2 2 j) PUnit.unit) := by
  rw [map_coord]
  rfl

private def srcVal : Fin 2 → A := ![6,18]
private def leftVal : Fin 2 → ZMod 8 := ![2,6]
private def rightVal : Fin 2 → ZMod 12 := ![6,6]
private def badVal : Fin 2 → ZMod 8 := ![0,2]
private theorem srcWords : ∀ i j k, srcVal i * srcVal j * srcVal k = 0 := by decide
private theorem leftWords : ∀ i j k, leftVal i * leftVal j * leftVal k = 0 := by decide
private theorem rightWords : ∀ i j k, rightVal i * rightVal j * rightVal k = 0 := by decide
private theorem badWords : ∀ i j k, badVal i * badVal j * badVal k = 0 := by decide
private abbrev src := point (S := A) srcVal srcWords
private abbrev suppliedLeft := point (S := ZMod 8) leftVal leftWords
private abbrev suppliedRight := point (S := ZMod 12) rightVal rightWords
private abbrev incompatibleLeft := point (S := ZMod 8) badVal badWords

private def readFst (j : Fin 2) : ZMod 8 :=
  (src ≫ e.hom ≫ pullback.fst left right ≫ coord (ZMod 8) 2 2 j) PUnit.unit
private def readSnd (j : Fin 2) : ZMod 12 :=
  (src ≫ e.hom ≫ pullback.snd left right ≫ coord (ZMod 12) 2 2 j) PUnit.unit

private theorem readFst_eq (j : Fin 2) : readFst j = castLeft (srcVal j) := by
  have h : e.hom ≫ pullback.fst left right = resLeft :=
    IsLimit.conePointUniqueUpToIso_hom_comp (tupleLimit 8 12 2 2) (limit.isLimit _) .left
  unfold readFst
  rw [← Category.assoc e.hom, h, map_read, point_read]

private theorem readSnd_eq (j : Fin 2) : readSnd j = castRight (srcVal j) := by
  have h : e.hom ≫ pullback.snd left right = resRight :=
    IsLimit.conePointUniqueUpToIso_hom_comp (tupleLimit 8 12 2 2) (limit.isLimit _) .right
  unfold readSnd
  rw [← Category.assoc e.hom, h, map_read, point_read]

example : (readFst 0, readFst 1) = (6, 2) ∧ (readSnd 0, readSnd 1) = (6, 6) := by
  rw [readFst_eq 0, readFst_eq 1, readSnd_eq 0, readSnd_eq 1]
  decide

example : readFst 0 * readFst 1 = 4 ∧ readSnd 0 * readSnd 1 = 0 := by
  rw [readFst_eq 0, readFst_eq 1, readSnd_eq 0, readSnd_eq 1]
  decide

private theorem suppliedCompat : suppliedLeft ≫ left = suppliedRight ≫ right := by
  apply hom_ext B 2 2
  intro j
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  rw [Category.assoc, Category.assoc, map_read, map_read, point_read, point_read]
  exact (by decide : ∀ j, gcdLeft (leftVal j) = gcdRight (rightVal j)) j

private def supplied : T ⟶ pullback left right :=
  pullback.lift suppliedLeft suppliedRight suppliedCompat

private def actualInv (j : Fin 2) : A := (supplied ≫ e.inv ≫ coord A 2 2 j) PUnit.unit

private theorem actualInv_fst (j : Fin 2) : castLeft (actualInv j) = leftVal j := by
  have h : e.inv ≫ resLeft = pullback.fst left right :=
    IsLimit.conePointUniqueUpToIso_inv_comp (tupleLimit 8 12 2 2) (limit.isLimit _) .left
  rw [actualInv, ← Category.assoc supplied,
    ← map_read (S := A) (S' := ZMod 8) castLeft (supplied ≫ e.inv) j,
    Category.assoc supplied, ← Category.assoc e.inv, h, ← Category.assoc supplied,
    supplied, pullback.lift_fst, point_read]

private theorem actualInv_snd (j : Fin 2) : castRight (actualInv j) = rightVal j := by
  have h : e.inv ≫ resRight = pullback.snd left right :=
    IsLimit.conePointUniqueUpToIso_inv_comp (tupleLimit 8 12 2 2) (limit.isLimit _) .right
  rw [actualInv, ← Category.assoc supplied,
    ← map_read (S := A) (S' := ZMod 12) castRight (supplied ≫ e.inv) j,
    Category.assoc supplied, ← Category.assoc e.inv, h, ← Category.assoc supplied,
    supplied, pullback.lift_snd, point_read]

private def answer : Fin 2 → A := ![18,6]
private theorem actualInv_eq (j : Fin 2) : actualInv j = answer j := by
  apply residue_ext 8 12
  · rw [actualInv_fst]
    exact (by decide : ∀ j, leftVal j = castLeft (answer j)) j
  · rw [actualInv_snd]
    exact (by decide : ∀ j, rightVal j = castRight (answer j)) j

example : (actualInv 0, actualInv 1) = (18, 6) ∧ actualInv 0 * actualInv 1 = 12 := by
  rw [actualInv_eq 0, actualInv_eq 1]
  decide

example : actualInv 0 * actualInv 1 * actualInv 0 = 0 := by
  have h := prod_coord A 2 2 (supplied ≫ e.inv) (![0,1,0] : Fin 3 → Fin 2)
  rw [Fin.prod_univ_three] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

example : ¬ ∃ z : T ⟶ pullback left right,
    z ≫ pullback.fst left right = incompatibleLeft ∧
      z ≫ pullback.snd left right = suppliedRight := by
  rintro ⟨z, h₀, h₁⟩
  have hc := congrArg (z ≫ ·) (pullback.condition (f := left) (g := right))
  rw [← Category.assoc, ← Category.assoc, h₀, h₁] at hc
  have hj := congrArg (· ≫ coord B 2 2 0) hc
  rw [Category.assoc, Category.assoc] at hj
  have h := ConcreteCategory.congr_hom hj PUnit.unit
  rw [map_read, map_read, point_read, point_read] at h
  exact (by decide : gcdLeft (badVal 0) ≠ gcdRight (rightVal 0)) h

end HigherTupleNoncoprimeCRTTest
