/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleNoncoprimeCRTSelection
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleNoncoprimeCRT
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin

/-!
The compatible pairs `(20,4)` modulo `64` and `(84,36)` modulo `96` recombine to
`(84,132)` modulo `192`. Selecting labels `(1,0,1)` repeats the second coordinate
and preserves a nonzero quadratic mixed product in each residue ring.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleNoncoprimeCRTSelectionTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev U := 𝟙_ Type
private abbrev X := ZMod 64
private abbrev Y := ZMod 96
private abbrev A := ZMod (Nat.lcm 64 96)
private abbrev G := ZMod (Nat.gcd 64 96)
private abbrev D (R : Type) [CommRing R] (r : ℕ) := higherInfinitesimalsTuple R 2 r
private abbrev castLeft := ZMod.castHom (Nat.dvd_lcm_left 64 96) X
private abbrev castRight := ZMod.castHom (Nat.dvd_lcm_right 64 96) Y
private abbrev gcdLeft := ZMod.castHom (Nat.gcd_dvd_left 64 96) G
private abbrev gcdRight := ZMod.castHom (Nat.gcd_dvd_right 64 96) G

local notation "rc[" R "," S "," f "]" =>
  (CommRingObjCat.Hom.mk (↾f) : CommRingObjCat.mk R ⟶ CommRingObjCat.mk S)

private abbrev left (r : ℕ) := map 2 r rc[X,G,gcdLeft]
private abbrev right (r : ℕ) := map 2 r rc[Y,G,gcdRight]
private abbrev lproj (r : ℕ) := pullback.fst (left r) (right r)
private abbrev rproj (r : ℕ) := pullback.snd (left r) (right r)
private abbrev compIso (r : ℕ) : D A r ≅ pullback (left r) (right r) :=
  noncoprimeCRTHigherTupleIso 64 96 2 r

private def labels : Fin 3 → Fin 2 := ![1, 0, 1]
private abbrev pick := pullback.map (left 2) (right 2) (left 3) (right 3)
  (select X 2 labels) (select Y 2 labels) (select G 2 labels)
  (map_select 2 2 rc[X,G,gcdLeft] labels) (map_select 2 2 rc[Y,G,gcdRight] labels)

private def point {R : Type} [CommRing R] (a : Fin 2 → R) (h : ∀ i j k, a i * a j * a k = 0) :
    U ⟶ D R 2 := lift R 2 2 (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.ext_apply fun _ ↦ h (w 0) (w 1) (w 2))

private theorem point_read {R : Type} [CommRing R] (a : Fin 2 → R)
    (h : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    (point a h ≫ coord R 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord R 2 2 _ _ j) PUnit.unit

private def leftVal : Fin 2 → X := ![20, 4]
private def rightVal : Fin 2 → Y := ![84, 36]
private def expected : Fin 2 → A := ![84, 132]
private theorem leftWords : ∀ i j k, leftVal i * leftVal j * leftVal k = 0 := by decide
private theorem rightWords : ∀ i j k, rightVal i * rightVal j * rightVal k = 0 := by decide
private abbrev lp := point leftVal leftWords
private abbrev rp := point rightVal rightWords

private theorem compat : lp ≫ left 2 = rp ≫ right 2 := by
  apply hom_ext G 2 2
  intro i
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  rw [Category.assoc, Category.assoc, map_coord, map_coord, ← Category.assoc, ← Category.assoc]
  change gcdLeft ((lp ≫ coord X 2 2 i) PUnit.unit) = gcdRight ((rp ≫ coord Y 2 2 i) PUnit.unit)
  rw [point_read, point_read]
  exact (by decide : ∀ j, gcdLeft (leftVal j) = gcdRight (rightVal j)) i

private def supplied : U ⟶ pullback (left 2) (right 2) := pullback.lift lp rp compat
private abbrev recombined := supplied ≫ (compIso 2).inv
private abbrev selected := recombined ≫ select A 2 labels
private abbrev selectFirst := selected ≫ (compIso 3).hom
private abbrev residueFirst := recombined ≫ (compIso 2).hom ≫ pick

private theorem residueFirst_via_pullback : residueFirst = supplied ≫ pick := by
  change (supplied ≫ (compIso 2).inv) ≫ (compIso 2).hom ≫ pick = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]

private theorem recombined_read (j : Fin 2) :
    (recombined ≫ coord A 2 2 j) PUnit.unit = expected j := by
  change coord A 2 2 j ((compIso 2).inv (supplied PUnit.unit)) = expected j
  apply residue_ext 64 96
  · rw [noncoprimeCRTHigherTupleIso_inv_coord, recombine₀]
    have h := ConcreteCategory.congr_hom (pullback.lift_fst lp rp compat) PUnit.unit
    change lproj 2 (supplied PUnit.unit) = lp PUnit.unit at h
    rw [h]
    exact (point_read _ _ _).trans ((by decide : ∀ j, leftVal j = castLeft (expected j)) j)
  · rw [noncoprimeCRTHigherTupleIso_inv_coord, recombine₁]
    have h := ConcreteCategory.congr_hom (pullback.lift_snd lp rp compat) PUnit.unit
    change rproj 2 (supplied PUnit.unit) = rp PUnit.unit at h
    rw [h]
    exact (point_read _ _ _).trans ((by decide : ∀ j, rightVal j = castRight (expected j)) j)

private theorem selected_read (j : Fin 3) : (selected ≫ coord A 2 3 j) PUnit.unit =
    expected (labels j) := by
  change ((recombined ≫ select A 2 labels) ≫ coord A 2 3 j) PUnit.unit = _
  rw [Category.assoc, select_coord]
  exact recombined_read _

/-- Select from the actual CRT reconstruction, repeating the second coordinate. -/
example : ∀ j : Fin 3, (selected ≫ coord A 2 3 j) PUnit.unit = (![132, 84, 132] : Fin 3 → A) j := by
  intro j
  rw [selected_read]
  fin_cases j <;> rfl

example : (selected ≫ coord A 2 3 0) PUnit.unit * (selected ≫ coord A 2 3 1) PUnit.unit = 144 := by
  rw [selected_read, selected_read]
  decide

example : (selected ≫ coord A 2 3 0) PUnit.unit * (selected ≫ coord A 2 3 1) PUnit.unit *
    (selected ≫ coord A 2 3 0) PUnit.unit = 0 := by
  have h := prod_coord A 2 3 selected (![0, 1, 0] : Fin 3 → Fin 3)
  rw [Fin.prod_univ_three] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

private theorem selectFirst_left (j : Fin 3) :
    (selectFirst ≫ lproj 3 ≫ coord X 2 3 j) PUnit.unit = castLeft (expected (labels j)) := by
  change (selected ≫ (compIso 3).hom ≫ lproj 3 ≫ coord X 2 3 j) PUnit.unit = _
  have h := (noncoprimeCRTHigherTupleIso_hom_fst_snd 64 96 2 3).1
  rw [← Category.assoc (compIso 3).hom, h, map_coord, ← Category.assoc]
  change castLeft ((selected ≫ coord A 2 3 j) PUnit.unit) = _
  rw [selected_read]

private theorem selectFirst_right (j : Fin 3) :
    (selectFirst ≫ rproj 3 ≫ coord Y 2 3 j) PUnit.unit = castRight (expected (labels j)) := by
  change (selected ≫ (compIso 3).hom ≫ rproj 3 ≫ coord Y 2 3 j) PUnit.unit = _
  have h := (noncoprimeCRTHigherTupleIso_hom_fst_snd 64 96 2 3).2
  rw [← Category.assoc (compIso 3).hom, h, map_coord, ← Category.assoc]
  change castRight ((selected ≫ coord A 2 3 j) PUnit.unit) = _
  rw [selected_read]

private theorem residueFirst_left (j : Fin 3) :
    (residueFirst ≫ lproj 3 ≫ coord X 2 3 j) PUnit.unit = leftVal (labels j) := by
  rw [residueFirst_via_pullback]
  simp only [Category.assoc, pullback.lift_fst_assoc, select_coord]
  rw [← Category.assoc, supplied, pullback.lift_fst, point_read]

private theorem residueFirst_right (j : Fin 3) :
    (residueFirst ≫ rproj 3 ≫ coord Y 2 3 j) PUnit.unit = rightVal (labels j) := by
  rw [residueFirst_via_pullback]
  simp only [Category.assoc, pullback.lift_snd_assoc, select_coord]
  rw [← Category.assoc, supplied, pullback.lift_snd, point_read]

private def mixedLeft (z : U ⟶ pullback (left 3) (right 3)) : X :=
  (z ≫ lproj 3 ≫ coord X 2 3 0) PUnit.unit * (z ≫ lproj 3 ≫ coord X 2 3 1) PUnit.unit
private def mixedRight (z : U ⟶ pullback (left 3) (right 3)) : Y :=
  (z ≫ rproj 3 ≫ coord Y 2 3 0) PUnit.unit * (z ≫ rproj 3 ≫ coord Y 2 3 1) PUnit.unit

example : mixedLeft selectFirst = 16 ∧ mixedRight selectFirst = 48 := by
  unfold mixedLeft mixedRight
  rw [selectFirst_left 0, selectFirst_left 1, selectFirst_right 0, selectFirst_right 1]
  decide

example : mixedLeft residueFirst = 16 ∧ mixedRight residueFirst = 48 := by
  unfold mixedLeft mixedRight
  rw [residueFirst_left 0, residueFirst_left 1, residueFirst_right 0, residueFirst_right 1]
  decide

/-- Both paths read the repeated label in the last position of each residue tuple. -/
example : (selectFirst ≫ lproj 3 ≫ coord X 2 3 2) PUnit.unit = 4 ∧
    (residueFirst ≫ lproj 3 ≫ coord X 2 3 2) PUnit.unit = 4 ∧
    (selectFirst ≫ rproj 3 ≫ coord Y 2 3 2) PUnit.unit = 36 ∧
    (residueFirst ≫ rproj 3 ≫ coord Y 2 3 2) PUnit.unit = 36 := by
  rw [selectFirst_left 2, residueFirst_left 2, selectFirst_right 2, residueFirst_right 2]
  decide

example : select A 2 labels ≫ (compIso 3).hom = (compIso 2).hom ≫ pick :=
  noncoprimeCRTHigherTupleIso_select 64 96 2 2 3 labels

end HigherTupleNoncoprimeCRTSelectionTests
