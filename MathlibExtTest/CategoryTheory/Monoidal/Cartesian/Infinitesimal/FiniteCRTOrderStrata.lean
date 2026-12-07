/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.FiniteCRTOrderStrata
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! The moduli `8`, `9`, and `25` give distinct coordinates in the three factor disks. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimals
open scoped MonObj RingObj

namespace FiniteCRTOrderStrataTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def moduli : Fin 3 → ℕ := ![8, 9, 25]
private theorem coprime : Pairwise fun i j ↦ (moduli i).Coprime (moduli j) := by
  show ∀ i j : Fin 3, i ≠ j → (moduli i).Coprime (moduli j)
  decide

private abbrev A := ZMod (∏ i, moduli i)
private abbrev B (i : Fin 3) := ZMod (moduli i)
private abbrev D (S : Type) [RingObj (C := Type) S] := higherInfinitesimals S
private abbrev coord := @higherInfinitesimals.ι
private abbrev F (k : ℕ) (i : Fin 3) := D (B i) k
private abbrev Q (k : ℕ) := ∏ᶜ F k

private abbrev compare (k : ℕ) : D A k ≅ Q k :=
  finiteCRTOrderIso moduli (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) coprime k

private theorem ordinary_pow {S : Type} [CommRing S] {T : Type}
    (f : T ⟶ S) (m : ℕ) (t : T) : (f ^ (m + 1)) t = (f t) ^ (m + 1) := by
  induction m with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ m ih =>
    rw [pow_succ]
    change (f ^ (m + 1)) t * f t = (f t) ^ (m + 1 + 1)
    exact (congrArg (fun a : S ↦ a * f t) ih).trans (pow_succ (f t) (m + 1)).symm

private def point {S : Type} [CommRing S] (k : ℕ) (a : S) (ha : a ^ (k + 1) = 0) :
    PUnit ⟶ D S k :=
  lift S k (↾fun _ ↦ a) (ConcreteCategory.ext_apply fun t ↦
    (ordinary_pow (↾fun _ : PUnit ↦ a) _ t).trans ha)

private theorem point_coord {S : Type} [CommRing S] (k : ℕ) (a : S)
    (ha : a ^ (k + 1) = 0) : coord S k (point k a ha PUnit.unit) = a :=
  ConcreteCategory.congr_hom (lift_ι S k _ _) PUnit.unit

private def thirty : PUnit ⟶ D A 2 := point 2 30 (by
  change (30 : ZMod 1800) ^ 3 = 0
  decide)

private theorem actualForward (i : Fin 3) (x : D A 2) :
    coord (B i) 2 (Pi.π (F 2) i ((compare 2).hom x)) =
      ZMod.prodEquivPi moduli coprime (coord A 2 x) i := by
  unfold compare finiteCRTOrderIso
  rw [Types.pi_lift_π_apply]
  have hom_coord : forward moduli (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) coprime 2 i ≫ coord (B i) 2 =
        (↾fun z ↦ ZMod.prodEquivPi moduli coprime (coord A 2 z) i) :=
    lift_ι (B i) 2 _ _
  exact ConcreteCategory.congr_hom hom_coord x

private theorem forward_at (i : Fin 3) :
    coord (B i) 2 (Pi.π (F 2) i ((compare 2).hom (thirty PUnit.unit))) = (30 : B i) := by
  rw [actualForward, show coord A 2 (thirty PUnit.unit) = 30 from point_coord 2 30 _,
    ZMod.prodEquivPi_apply]
  exact map_natCast _ 30

example :
    coord (B 0) 2 (Pi.π (F 2) 0 ((compare 2).hom (thirty PUnit.unit))) = 6 ∧
    coord (B 1) 2 (Pi.π (F 2) 1 ((compare 2).hom (thirty PUnit.unit))) = 3 ∧
    coord (B 2) 2 (Pi.π (F 2) 2 ((compare 2).hom (thirty PUnit.unit))) = 5 :=
  ⟨(forward_at 0).trans (by decide), (forward_at 1).trans (by decide),
    (forward_at 2).trans (by decide)⟩

example : thirty PUnit.unit ∉ Set.range (orderInclusion A (show 1 ≤ 2 by decide)) := by
  rintro ⟨x, hx⟩
  have ho := ConcreteCategory.congr_hom (orderInclusion_ι A (show 1 ≤ 2 by decide)) x
  change coord A 2 (orderInclusion A (show 1 ≤ 2 by decide) x) = coord A 1 x at ho
  have ho' : (30 : A) = coord A 1 x :=
    (point_coord 2 30 (by decide)).symm.trans
      ((congrArg (fun z : D A 2 ↦ coord A 2 z) hx).symm.trans ho)
  have hp := comp_ι_pow A 1 (𝟙 (D A 1))
  rw [Category.id_comp] at hp
  have hz := (ordinary_pow (coord A 1) 1 x).symm.trans (ConcreteCategory.congr_hom hp x)
  change coord A 1 x ^ 2 = (0 : A) at hz
  rw [← ho'] at hz
  exact (by decide : (30 : A) ^ 2 ≠ 0) hz

private def inverseVal (i : Fin 3) : B i := (![4, 6, 10] : Fin 3 → ℕ) i
private theorem inverseVal_power : ∀ i, inverseVal i ^ 3 = 0 := by decide
private def supplied : PUnit ⟶ Q 2 :=
  Pi.lift (fun i ↦ point 2 (inverseVal i) (inverseVal_power i))

private theorem supplied_coord (i : Fin 3) :
    coord (B i) 2 (Pi.π (F 2) i (supplied PUnit.unit)) = inverseVal i := by
  unfold supplied
  rw [Types.pi_lift_π_apply]
  exact point_coord 2 (inverseVal i) _

-- Read all three original CRT coordinates of the inverse on independently supplied points.
private theorem inverse_at (i : Fin 3) :
    ZMod.prodEquivPi moduli coprime (coord A 2 ((compare 2).inv (supplied PUnit.unit))) i =
      inverseVal i := by
  have h : coord A 2 ((compare 2).inv (supplied PUnit.unit)) =
      (ZMod.prodEquivPi moduli coprime).symm
        (fun j ↦ coord (B j) 2 (Pi.π (F 2) j (supplied PUnit.unit))) := by
    have inv_coord : (compare 2).inv ≫ coord A 2 =
        (↾fun x ↦ (ZMod.prodEquivPi moduli coprime).symm
          (fun j ↦ coord (B j) 2 (Pi.π (F 2) j x))) := by
      simp only [compare, finiteCRTOrderIso, inverse, lift_ι]
    exact ConcreteCategory.congr_hom inv_coord (supplied PUnit.unit)
  rw [h, RingEquiv.apply_symm_apply]
  exact supplied_coord i

example : coord A 2 ((compare 2).inv (supplied PUnit.unit)) = 60 := by
  apply (ZMod.prodEquivPi moduli coprime).injective
  funext i
  rw [inverse_at, ZMod.prodEquivPi_apply]
  exact ((by decide : ∀ j : Fin 3, inverseVal j = (60 : B j)) i).trans (map_natCast _ 60).symm

-- Read the native round trip on the independently lifted factor points.
example (i : Fin 3) :
    coord (B i) 2 (Pi.π (F 2) i ((compare 2).hom ((compare 2).inv (supplied PUnit.unit)))) =
      inverseVal i :=
  (actualForward i _).trans (inverse_at i)

example : orderInclusion A (show 2 ≤ 3 by decide) ≫ (compare 3).hom =
    (compare 2).hom ≫ Pi.lift (fun i ↦ Pi.π (F 2) i ≫
      orderInclusion (B i) (show 2 ≤ 3 by decide)) :=
  finiteCRTOrderIso_orderInclusion moduli (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) coprime (show 2 ≤ 3 by decide)

private def fourTwenty : PUnit ⟶ D A 1 := point 1 420 (by
  change (420 : ZMod 1800) ^ 2 = 0
  decide)

private abbrev orderStep : 1 ≤ 2 := by decide

private abbrev sourceThenCRT : D A 1 ⟶ Q 2 :=
  orderInclusion A orderStep ≫ (compare 2).hom

private abbrev crtThenFactors : D A 1 ⟶ Q 2 :=
  (compare 1).hom ≫ Limits.Pi.map (f := F 1) (g := F 2) (fun i ↦ orderInclusion (B i) orderStep)

private theorem readCRT (k : ℕ) (i : Fin 3) (x : D A k) :
    coord (B i) k (Pi.π (F k) i ((compare k).hom x)) =
      ZMod.prodEquivPi moduli coprime (coord A k x) i := by
  unfold compare finiteCRTOrderIso
  rw [Types.pi_lift_π_apply]
  have step : forward moduli (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) coprime k i ≫ coord (B i) k =
        (↾fun z ↦ ZMod.prodEquivPi moduli coprime (coord A k z) i) :=
    lift_ι (B i) k _ _
  exact ConcreteCategory.congr_hom step x

private theorem readSourceThenCRT (i : Fin 3) :
    coord (B i) 2 (Pi.π (F 2) i (sourceThenCRT (fourTwenty PUnit.unit))) = (420 : B i) := by
  let x := fourTwenty PUnit.unit
  change coord (B i) 2 (Pi.π (F 2) i ((compare 2).hom (orderInclusion A orderStep x))) = _
  rw [readCRT]
  have h := ConcreteCategory.congr_hom (orderInclusion_ι A orderStep) x
  change coord A 2 (orderInclusion A orderStep x) = coord A 1 x at h
  have hx : coord A 1 x = 420 := point_coord 1 420 (by decide)
  rw [h, hx, ZMod.prodEquivPi_apply]
  exact map_natCast _ 420

private theorem readCRTThenFactors (i : Fin 3) :
    coord (B i) 2 (Pi.π (F 2) i (crtThenFactors (fourTwenty PUnit.unit))) = (420 : B i) := by
  let y := (compare 1).hom (fourTwenty PUnit.unit)
  let f (j : Fin 3) : F 1 j ⟶ F 2 j := orderInclusion (B j) orderStep
  change coord (B i) 2 (Pi.π (F 2) i (Limits.Pi.map f y)) = _
  have h := ConcreteCategory.congr_hom (Limits.Pi.map_π f i) y
  change Pi.π (F 2) i (Limits.Pi.map f y) = f i (Pi.π (F 1) i y) at h
  rw [h]
  have hj := ConcreteCategory.congr_hom (orderInclusion_ι (B i) orderStep) (Pi.π (F 1) i y)
  change coord (B i) 2 (f i (Pi.π (F 1) i y)) = coord (B i) 1 (Pi.π (F 1) i y) at hj
  rw [hj]
  change coord (B i) 1 (Pi.π (F 1) i ((compare 1).hom (fourTwenty PUnit.unit))) = _
  rw [readCRT, show coord A 1 (fourTwenty PUnit.unit) = 420 from point_coord 1 420 _,
    ZMod.prodEquivPi_apply]
  exact map_natCast _ 420

-- Read both order maps separately on the native square-zero point of coordinate `420`.
example :
    coord (B 0) 2 (Pi.π (F 2) 0 (sourceThenCRT (fourTwenty PUnit.unit))) = 4 ∧
    coord (B 1) 2 (Pi.π (F 2) 1 (sourceThenCRT (fourTwenty PUnit.unit))) = 6 ∧
    coord (B 2) 2 (Pi.π (F 2) 2 (sourceThenCRT (fourTwenty PUnit.unit))) = 20 :=
  ⟨(readSourceThenCRT 0).trans (by decide), (readSourceThenCRT 1).trans (by decide),
    (readSourceThenCRT 2).trans (by decide)⟩

example :
    coord (B 0) 2 (Pi.π (F 2) 0 (crtThenFactors (fourTwenty PUnit.unit))) = 4 ∧
    coord (B 1) 2 (Pi.π (F 2) 1 (crtThenFactors (fourTwenty PUnit.unit))) = 6 ∧
    coord (B 2) 2 (Pi.π (F 2) 2 (crtThenFactors (fourTwenty PUnit.unit))) = 20 :=
  ⟨(readCRTThenFactors 0).trans (by decide), (readCRTThenFactors 1).trans (by decide),
    (readCRTThenFactors 2).trans (by decide)⟩

private def emptyModuli : PEmpty.{1} → ℕ := PEmpty.elim
private theorem emptyCoprime : Pairwise fun i j ↦ (emptyModuli i).Coprime (emptyModuli j) :=
  fun {i} ↦ i.elim

-- The product of no factor disks is a singleton, as is the disk in modulus one.
example : Unique (D (ZMod (∏ i, emptyModuli i)) 2) := by
  let e := finiteCRTOrderIso emptyModuli (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) emptyCoprime 2
  let prod := Types.productIso (fun i ↦ D (ZMod (emptyModuli i)) 2)
  let E := e.toEquiv.trans prod.toEquiv
  let center : ∀ i : PEmpty.{1}, D (ZMod (emptyModuli i)) 2 := fun i ↦ i.elim
  exact ⟨⟨E.symm center⟩, fun x ↦ E.injective (by
    change E x = E (E.symm center)
    rw [Equiv.apply_symm_apply]
    funext i
    exact i.elim)⟩

end FiniteCRTOrderStrataTest
