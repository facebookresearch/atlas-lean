/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductFactorMorphism
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! Selected factors reduce independently modulo five and modulo seven. -/

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj CommRingObj DualNumber

noncomputable section

namespace SquareZeroIndexedProductFactorMorphismTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A
private abbrev E (A : Type) [CommRing A] := DualNumber (DualNumber A)
private abbrev I := Fin 3
private abbrev J := Fin 3
private def u (j : J) : I := if j = 1 then 0 else 1
private def modulus (j : J) : ℕ := if j = 1 then 7 else 5
private abbrev S (j : J) := E (ZMod (modulus j))
private abbrev P := I → E ℤ
private abbrev Q := (j : J) → S j

private def dualMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    DualNumber A →+* DualNumber B where
  toFun z := ⟨f z.fst, f z.snd⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl
  map_mul' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl

private def reduction (j : J) : E ℤ →+* S j :=
  dualMap (dualMap (Int.castRingHom (ZMod (modulus j))))

private abbrev f (j : J) : E ℤ ⟶ S j := ↾reduction j
private instance (j : J) : IsRingHom (f j) where
  zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (reduction j)
  one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (reduction j)
  add_hom := ConcreteCategory.hom_ext _ _ fun x ↦ map_add (reduction j) x.1 x.2
  mul_hom := ConcreteCategory.hom_ext _ _ fun x ↦ map_mul (reduction j) x.1 x.2

private abbrev proj {K : Type} {V : K → Type} (k : K) : ((k : K) → V k) ⟶ V k :=
  ↾fun x ↦ x k

private instance {K : Type} {V : K → Type} [∀ k, CommRing (V k)] (k : K) :
    IsRingHom (proj (V := V) k) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def carrierLimit {K : Type} (V : K → Type) :
    IsLimit (Fan.mk ((k : K) → V k) (proj (V := V))) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun x k ↦ s.proj k x) (fun _ _ ↦ rfl) (fun s m hm ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    funext k
    exact ConcreteCategory.congr_hom (hm k) x)

private abbrev R : I → Type := fun _ ↦ E ℤ
private abbrev p := proj (V := R)
private abbrev q := proj (V := S)
private abbrev isoP := indexedProductDiskIso p (carrierLimit R)
private abbrev isoQ := indexedProductDiskIso q (carrierLimit S)
private abbrev diskMap := indexedDiskFactorMorphism u p q f (carrierLimit S)
private abbrev pickI (i : I) := Pi.π (fun i ↦ D (R i)) i
private abbrev pickJ (j : J) := Pi.π (fun j ↦ D (S j)) j
private abbrev select : (∏ᶜ fun i ↦ D (R i)) ⟶ (∏ᶜ fun j ↦ D (S j)) :=
  Pi.map' u (fun j ↦ map (f j))

private def outer (n : ℤ) : E ℤ := TrivSqZeroExt.inr (n : DualNumber ℤ)
private def inner (n : ℤ) : E ℤ := TrivSqZeroExt.inl (TrivSqZeroExt.inr n : DualNumber ℤ)
private theorem inner_sq (n : ℤ) : inner n * inner n = 0 := by
  let a : DualNumber ℤ := TrivSqZeroExt.inr n
  calc
    inner n * inner n = (TrivSqZeroExt.inl (a * a) : E ℤ) :=
      TrivSqZeroExt.inl_mul_inl (DualNumber ℤ) a a
    _ = 0 := by
      have h : a * a = 0 := TrivSqZeroExt.inr_mul_inr ℤ n n
      rw [h, TrivSqZeroExt.inl_zero]

private def raw (b : Bool) (i : I) : E ℤ :=
  if b then outer (if i = 0 then 10 else if i = 1 then 7 else 11)
  else inner (if i = 0 then 2 else if i = 1 then 3 else 4)

private def pt : Bool ⟶ D P := firstOrderInfinitesimals.lift (↾raw)
  (ConcreteCategory.hom_ext _ _ (fun b ↦ funext fun i ↦ by
    cases b
    · exact inner_sq _
    · exact TrivSqZeroExt.inr_mul_inr _ _ _))

private theorem coord (b : Bool) : ι P (pt b) = raw b := by
  have h : pt ≫ ι P = ↾raw := by unfold pt; rw [lift_ι]
  exact ConcreteCategory.congr_hom h b

private theorem isoP_coord (z : D P) (i : I) :
    ι (E ℤ) (pickI i (isoP.hom z)) = (ι P z) i := by
  have h := indexedProductDiskIso_hom_π p (carrierLimit R) i
  exact ConcreteCategory.congr_hom
    ((congrArg (fun f ↦ f ≫ ι (E ℤ)) h).trans (map_ι (p i))) z

private theorem isoQ_coord (z : D Q) (j : J) : ι (S j) (pickJ j (isoQ.hom z)) = (ι Q z) j := by
  have h := indexedProductDiskIso_hom_π q (carrierLimit S) j
  exact ConcreteCategory.congr_hom ((congrArg (fun f ↦ f ≫ ι (S j)) h).trans (map_ι (q j))) z

-- The native Pi projection first selects and then applies the actual factor disk map.
private theorem selected (z : D P) (j : J) :
    ι (S j) (pickJ j (select (isoP.hom z))) = reduction j ((ι P z) (u j)) := by
  have h : select ≫ pickJ j = pickI (u j) ≫ map (f j) := Pi.map'_comp_π _ _ _
  refine (congrArg (fun k ↦ ι (S j) (k (isoP.hom z))) h).trans ?_
  exact (ConcreteCategory.congr_hom (map_ι (f j)) _).trans
    (congrArg (reduction j) (isoP_coord z (u j)))

-- The other path independently reads the native carrier fan lift on the disk coordinate.
private theorem carrier (z : D P) (j : J) : (ι Q (diskMap z)) j = reduction j ((ι P z) (u j)) := by
  let r : P ⟶ Q := factorMorphismCarrierLift u p q f (carrierLimit S)
  let := isRingHom_factorMorphismCarrierLift u p q f (carrierLimit S)
  have h : diskMap ≫ ι Q = ι P ≫ r := map_ι r
  have hj : r ≫ q j = p (u j) ≫ f j := Fan.IsLimit.fac (carrierLimit S) _ j
  exact (congrArg (fun h : D P ⟶ Q ↦ h z j) h).trans (ConcreteCategory.congr_hom hj (ι P z))

private def viaSelection (z : D P) (j : J) : S j := ι (S j) (pickJ j (select (isoP.hom z)))
private def viaCarrier (z : D P) (j : J) : S j := ι (S j) (pickJ j (isoQ.hom (diskMap z)))

example : (viaSelection (pt true) 0).snd.fst = 2 ∧ (viaSelection (pt true) 1).snd.fst = 3 ∧
    (viaSelection (pt true) 2).snd.fst = 2 := by
  simp only [viaSelection, selected, coord]
  exact ⟨rfl, rfl, rfl⟩

example : (viaCarrier (pt true) 0).snd.fst = 2 ∧ (viaCarrier (pt true) 1).snd.fst = 3 ∧
    (viaCarrier (pt true) 2).snd.fst = 2 := by
  simp only [viaCarrier, isoQ_coord, carrier, coord]
  exact ⟨rfl, rfl, rfl⟩

private theorem source_product (j : J) :
    viaSelection (multiply P (pt true, pt false)) j =
      reduction j (raw true (u j) * raw false (u j)) := by
  rw [viaSelection, selected]
  have h := ConcreteCategory.congr_hom (multiply_ι P) ((pt true, pt false) : D P ⊗ D P)
  change ι P (multiply P (pt true, pt false)) = ι P (pt true) * ι P (pt false) at h
  rw [h, coord, coord]
  rfl

private def targetAt (j : J) : S j :=
  ι (S j) (pickJ j (isoQ.hom (multiply Q (diskMap (pt true), diskMap (pt false)))))

private theorem target_product (j : J) :
    targetAt j = reduction j (raw true (u j)) * reduction j (raw false (u j)) := by
  rw [targetAt, isoQ_coord]
  have h := ConcreteCategory.congr_hom (multiply_ι Q)
    ((diskMap (pt true), diskMap (pt false)) : D Q ⊗ D Q)
  change ι Q (multiply Q (diskMap (pt true), diskMap (pt false))) =
    ι Q (diskMap (pt true)) * ι Q (diskMap (pt false)) at h
  rw [h]
  change (ι Q (diskMap (pt true))) j * (ι Q (diskMap (pt false))) j = _
  rw [carrier, carrier, coord, coord]

example : (viaSelection (multiply P (pt true, pt false)) 0).snd.snd = 1 ∧
    (viaSelection (multiply P (pt true, pt false)) 1).snd.snd = 6 ∧
    (viaSelection (multiply P (pt true, pt false)) 2).snd.snd = 1 := by
  simp only [source_product]
  exact ⟨rfl, rfl, rfl⟩

example : (targetAt 0).snd.snd = 1 ∧ (targetAt 1).snd.snd = 6 ∧ (targetAt 2).snd.snd = 1 := by
  simp only [target_product]
  exact ⟨rfl, rfl, rfl⟩

end SquareZeroIndexedProductFactorMorphismTest
