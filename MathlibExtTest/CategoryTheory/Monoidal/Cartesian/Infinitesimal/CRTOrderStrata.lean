/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.CRTOrderStrata
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! The point `60` has coordinates `(12,6)` modulo `16` and `9`. It passes from order one
to order two, while `114`, with coordinates `(2,6)`, is admitted at order three only. -/

noncomputable section

open CategoryTheory Limits higherInfinitesimals
open scoped MonObj RingObj

namespace CRTOrderStrataTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev cop : (16 : ℕ).Coprime 9 := by decide
private abbrev A := ZMod (16 * 9)
private abbrev D (k : ℕ) := higherInfinitesimals A k
private abbrev d₁ (k : ℕ) := higherInfinitesimals (ZMod 16) k
private abbrev d₂ (k : ℕ) := higherInfinitesimals (ZMod 9) k
local notation "coord" => higherInfinitesimals.ι
private abbrev crt := ZMod.chineseRemainder cop

private abbrev comparison (k : ℕ) : D k ≅ (d₁ k × d₂ k : Type) :=
  crtOrderIso (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) cop k

private theorem evalPower {T S : Type} [CommRing S] (f : T ⟶ S) (n : ℕ) (z : T) :
    (f ^ n) z = (f z) ^ n := by
  induction n with
  | zero => simp only [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ]
    change (f ^ n) z * f z = (f z) ^ (n + 1)
    exact (congrArg (· * f z) ih).trans (pow_succ (f z) n).symm

private def point {S : Type} [CommRing S] (a : S) (k : ℕ) (h : a ^ (k + 1) = 0) :
    higherInfinitesimals S k := by
  let f : PUnit ⟶ S := ↾fun _ ↦ a
  have hf : f ^ (k + 1) = 0 := ConcreteCategory.ext_apply fun z ↦ (evalPower f _ z).trans h
  exact lift S k f hf PUnit.unit

private theorem point_coord {S : Type} [CommRing S] (a : S) (k : ℕ) (h : a ^ (k + 1) = 0) :
    coord S k (point a k h) = a := by
  unfold point
  exact ConcreteCategory.congr_hom (lift_ι S k _ _) PUnit.unit

private theorem order_coord {S : Type} [CommRing S] {k l : ℕ} (h : k ≤ l)
    (z : higherInfinitesimals S k) : coord S l (orderInclusion S h z) = coord S k z :=
  ConcreteCategory.congr_hom (orderInclusion_ι S h) z

private abbrev firstPoint : D 1 := point 60 1 (by decide)
private abbrev factorPair : d₁ 2 × d₂ 2 := ⟨point 12 2 (by decide), point 6 2 (by decide)⟩
private abbrev thirdPoint : D 3 := point 114 3 (by decide)

example : crt (coord A 1 firstPoint) = (12, 6) := by
  rw [point_coord]
  decide

example : crt.symm (coord (ZMod 16) 2 factorPair.1, coord (ZMod 9) 2 factorPair.2) = 60 := by
  change crt.symm (coord (ZMod 16) 2 (point (12 : ZMod 16) 2 (by decide)),
    coord (ZMod 9) 2 (point (6 : ZMod 9) 2 (by decide))) = 60
  rw [point_coord, point_coord]
  exact crt.injective ((crt.apply_symm_apply _).trans (by decide))

example : crt (coord A 2 (orderInclusion A (show 1 ≤ 2 by decide) firstPoint)) = (12, 6) := by
  rw [order_coord, point_coord]
  decide

example : (coord (ZMod 16) 2 ((comparison 2).hom
      (orderInclusion A (show 1 ≤ 2 by decide) firstPoint)).1,
    coord (ZMod 9) 2 ((comparison 2).hom
      (orderInclusion A (show 1 ≤ 2 by decide) firstPoint)).2) = (12, 6) := by
  rw [crtOrderIso_hom_coords, order_coord, point_coord]
  decide

example : coord A 2 ((comparison 2).inv factorPair) = 60 := by
  rw [crtOrderIso_inv_coord]
  change crt.symm (coord (ZMod 16) 2 (point (12 : ZMod 16) 2 (by decide)),
    coord (ZMod 9) 2 (point (6 : ZMod 9) 2 (by decide))) = 60
  rw [point_coord, point_coord]
  exact crt.injective ((crt.apply_symm_apply _).trans (by decide))

private theorem third_coords : crt (coord A 3 thirdPoint) = (2, 6) := by
  rw [point_coord]
  decide

example : thirdPoint ∉ Set.range (orderInclusion A (show 2 ≤ 3 by decide)) := by
  rintro ⟨z, hz⟩
  have hc := order_coord (show 2 ≤ 3 by decide) z
  rw [hz] at hc
  have he := comp_ι_pow A 2 (𝟙 (D 2))
  rw [Category.id_comp] at he
  have hv := ConcreteCategory.congr_hom he z
  rw [evalPower, ← hc, point_coord] at hv
  change (114 : A) ^ 3 = 0 at hv
  have h := congrArg (fun a : A ↦ (crt a).1) hv
  have h₀ : (crt (114 : A)).1 = 2 := congrArg _root_.Prod.fst (by decide : crt 114 = (2, 6))
  rw [map_pow, map_zero] at h
  change (crt (114 : A)).1 ^ 3 = 0 at h
  rw [h₀] at h
  exact (by decide : (2 : ZMod 16) ^ 3 ≠ 0) h

private abbrev factorPair₁ : d₁ 1 × d₂ 1 := ⟨point 12 1 (by decide), point 6 1 (by decide)⟩

example : (coord (ZMod 16) 2 (orderInclusion (ZMod 16) (show 1 ≤ 2 by decide) factorPair₁.1),
    coord (ZMod 9) 2 (orderInclusion (ZMod 9) (show 1 ≤ 2 by decide) factorPair₁.2)) = (12, 6) := by
  rw [order_coord, order_coord]
  exact _root_.Prod.ext (point_coord (12 : ZMod 16) 1 (by decide))
    (point_coord (6 : ZMod 9) 1 (by decide))

example : orderInclusion A (show 1 ≤ 2 by decide) ≫ (comparison 2).hom =
    (comparison 1).hom ≫
      (↾Prod.map (orderInclusion (ZMod 16) (show 1 ≤ 2 by decide))
        (orderInclusion (ZMod 9) (show 1 ≤ 2 by decide))) :=
  crtOrderIso_naturality (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) cop (by decide)

private theorem criterion_repeat : IsIso (orderInclusion A (show 1 ≤ 2 by decide)) :=
  (isIso_crtOrderInclusion_iff (p := 2) (q := 3) (a := 4) (b := 2)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) Nat.prime_two Nat.prime_three (by decide) (by decide) (by decide)
    (show 1 ≤ 2 by decide)).2 (by decide)

private abbrev cubeFiber {S : Type} [CommRing S] :=
  Types.equalizerIso ((𝟙 S : S ⟶ S) ^ (2 + 1)) (0 : S ⟶ S)

private def cubeElt {S : Type} [CommRing S] (a : S) (ha : a ^ 3 = 0) :
    {x : S // ((𝟙 S : S ⟶ S) ^ (2 + 1)) x = (0 : S ⟶ S) x} :=
  ⟨a, (evalPower (𝟙 S) 3 a).trans ha⟩

private theorem fiberRead {S : Type} [CommRing S]
    (x : {a : S // ((𝟙 S : S ⟶ S) ^ (2 + 1)) a = (0 : S ⟶ S) a}) :
    coord S 2 (cubeFiber.inv x) = x.val :=
  ConcreteCategory.congr_hom (Types.equalizerIso_inv_comp_ι _ _) x

private theorem fiberReadPack {S : Type} [CommRing S]
    (x : {a : S // ((𝟙 S : S ⟶ S) ^ (2 + 1)) a = (0 : S ⟶ S) a}) :
    (cubeFiber.hom (cubeFiber.inv x)).val = x.val := by
  have h := ConcreteCategory.congr_hom (Types.equalizerIso_hom_comp_subtype
    ((𝟙 S : S ⟶ S) ^ (2 + 1)) (0 : S ⟶ S)) (cubeFiber.inv x)
  exact h.trans (fiberRead x)

private abbrev ordinaryDisk (S : Type) [CommRing S] :=
  higherInfinitesimals.typeDiskEquiv (S := S) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 2

private theorem readOrdinaryDiskInv {S : Type} [CommRing S] (x : {a : S // a ^ 3 = 0}) :
    coord S 2 ((ordinaryDisk S).symm x) = x.val := by
  change coord S 2 (cubeFiber.inv (cubeElt x.val x.property)) = x.val
  exact fiberRead _

example :
    let z := (comparison 2).hom (cubeFiber.inv (cubeElt (60 : A) (by decide)))
    (coord (ZMod 16) 2 z.1, coord (ZMod 9) 2 z.2) = (12, 6) := by
  let x := cubeFiber.inv (cubeElt (60 : A) (by decide))
  let y := higherInfinitesimals.crtPowerEquiv cop 2 (ordinaryDisk A x)
  unfold comparison crtOrderIso
  change (coord (ZMod 16) 2 ((ordinaryDisk (ZMod 16)).symm y.1),
    coord (ZMod 9) 2 ((ordinaryDisk (ZMod 9)).symm y.2)) = _
  rw [readOrdinaryDiskInv, readOrdinaryDiskInv]
  change crt (cubeFiber.hom x).val = _
  rw [fiberReadPack]
  decide

example : coord A 2 ((comparison 2).inv
    (cubeFiber.inv (cubeElt (12 : ZMod 16) (by decide)),
      cubeFiber.inv (cubeElt (6 : ZMod 9) (by decide)))) = 60 := by
  let x := cubeFiber.inv (cubeElt (12 : ZMod 16) (by decide))
  let y := cubeFiber.inv (cubeElt (6 : ZMod 9) (by decide))
  unfold comparison crtOrderIso
  change coord A 2 ((ordinaryDisk A).symm ((higherInfinitesimals.crtPowerEquiv cop 2).symm
    (ordinaryDisk (ZMod 16) x, ordinaryDisk (ZMod 9) y))) = _
  rw [readOrdinaryDiskInv]
  change crt.symm ((cubeFiber.hom x).val, (cubeFiber.hom y).val) = _
  rw [fiberReadPack, fiberReadPack]
  exact crt.injective ((crt.apply_symm_apply _).trans (by decide))

end CRTOrderStrataTest
