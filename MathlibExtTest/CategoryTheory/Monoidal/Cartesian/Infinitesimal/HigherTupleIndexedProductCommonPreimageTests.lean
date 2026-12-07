/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductCommonPreimage
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Two reductions of one selected factor must come from a common native order-three tuple. -/

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

noncomputable section

namespace HigherTupleIndexedProductCommonPreimageTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev I := Fin 2
private abbrev C := ZMod 256
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [CommRing A] := higherInfinitesimalsTuple A 3 2
private abbrev R : I → CommRingObjCat Type := fun _ ↦ .mk C
private def modulus (j : Bool) : ℕ := if j then 32 else 64
private abbrev V (j : Bool) := ZMod (modulus j)
private abbrev S : Bool → CommRingObjCat Type := fun j ↦ .mk (V j)
private abbrev A : I → Type := fun _ ↦ D C
private abbrev B : Bool → Type := fun j ↦ D (V j)
private def choose (_ : Bool) : I := 0

private def project {K : Type} (F : K → Type) [∀ i, CommRing (F i)] (i : K) :
    CommRingObjCat.mk (∀ j, F j) ⟶ CommRingObjCat.mk (F i) where
  hom := ↾fun x ↦ x i
  isRingHom := { zero_hom := rfl, one_hom := rfl, add_hom := rfl, mul_hom := rfl }

private abbrev p := project (fun _ : I ↦ C)
private abbrev q := project V
private abbrev hp := (Types.productLimitCone (fun _ : I ↦ C)).isLimit
private abbrev hq := (Types.productLimitCone V).isLimit
private abbrev P := CommRingObjCat.mk (I → C)
private abbrev Q := CommRingObjCat.mk ((j : Bool) → V j)
private lemma modulus_dvd (j : Bool) : modulus j ∣ 256 := by cases j <;> decide
private def reduce (j : Bool) : C →+* V j := ZMod.castHom (modulus_dvd j) (V j)
private def ringMap (j : Bool) : R (choose j) ⟶ S j where
  hom := ↾fun x ↦ reduce j x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ (reduce j).map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ (reduce j).map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ (reduce j).map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ (reduce j).map_mul x.1 x.2) }

-- All quartic words vanish, including repeated indices; the mixed quadratic need not vanish.
private def value (s : Bool) (i : Fin 2) : C := if i = 0 then (if s then 8 else 4) else 12
private lemma word_zero (s : Bool) (w : Fin 4 → Fin 2) : ∏ i, value s (w i) = 0 := by
  rw [Fin.prod_univ_four]
  have h : ∀ (s : Bool) (i j k l : Fin 2),
      value s i * value s j * value s k * value s l = 0 := by decide
  exact h s (w 0) (w 1) (w 2) (w 3)

private def tuple (s : Bool) : T ⟶ D C := lift C 3 2 (fun i ↦ ↾fun _ ↦ value s i) (by
  intro w
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_four]
  change value s (w 0) * value s (w 1) * value s (w 2) * value s (w 3) = 0
  simpa only [Fin.prod_univ_four] using word_zero s w)

private lemma tuple_coord (s : Bool) (i : Fin 2) :
    coord C 3 2 i (tuple s PUnit.unit) = value s i := by
  have h : tuple s ≫ coord C 3 2 i = ↾fun _ ↦ value s i := by
    unfold tuple
    rw [lift_coord]
  exact ConcreteCategory.congr_hom h PUnit.unit

private abbrev factor (j : Bool) := map 3 2 (ringMap j)
private abbrev selected : (∏ᶜ A) ⟶ ∏ᶜ B := Pi.map' choose factor
private abbrev sourcePoint : ∏ᶜ A := Pi.lift (fun i ↦ tuple (i != 0)) PUnit.unit
private def localPoint (j : Bool) : B j := factor j (tuple j PUnit.unit)
private def incompatible : ∏ᶜ B := Pi.lift (fun j ↦ ↾fun _ : T ↦ localPoint j) PUnit.unit

private lemma factor_coord (j : Bool) (x : D C) (i : Fin 2) :
    coord (V j) 3 2 i (factor j x) = reduce j (coord C 3 2 i x) :=
  ConcreteCategory.congr_hom (map_coord 3 2 (ringMap j) i) x

private lemma selected_coord (x : ∏ᶜ A) (j : Bool) (i : Fin 2) :
    coord (V j) 3 2 i (Pi.π B j (selected x)) =
      reduce j (coord C 3 2 i (Pi.π A (choose j) x)) := by
  have h := ConcreteCategory.congr_hom (Pi.map'_comp_π (f := A) (g := B) choose factor j) x
  change Pi.π B j (selected x) = factor j (Pi.π A (choose j) x) at h
  rw [h, factor_coord]

private lemma positive_coord (j : Bool) (i : Fin 2) :
    coord (V j) 3 2 i (Pi.π B j (selected sourcePoint)) = reduce j (value false i) := by
  rw [selected_coord, Types.pi_lift_π_apply]
  exact congrArg (reduce j) (tuple_coord false i)

example : coord (V false) 3 2 0 (Pi.π B false (selected sourcePoint)) = 4 ∧
    coord (V true) 3 2 0 (Pi.π B true (selected sourcePoint)) = 4 := by
  rw [positive_coord, positive_coord]
  exact ⟨rfl, rfl⟩

private def compatible : ∏ᶜ B :=
  Pi.lift (fun j ↦ ↾fun _ : T ↦ factor j (tuple false PUnit.unit)) PUnit.unit

-- Assemble the target tuple separately, then exhibit a single source tuple for both labels.
example : compatible ∈ Set.range selected := by
  refine ⟨sourcePoint, ?_⟩
  let actual : T ⟶ ∏ᶜ B := ↾fun _ ↦ selected sourcePoint
  let expected : T ⟶ ∏ᶜ B := ↾fun _ ↦ compatible
  have h : actual = expected := by
    apply Pi.hom_ext
    intro j
    apply ConcreteCategory.hom_ext
    intro t
    change Pi.π B j (selected sourcePoint) = Pi.π B j compatible
    have hj := ConcreteCategory.congr_hom (Pi.map'_comp_π (f := A) (g := B) choose factor j)
      sourcePoint
    change Pi.π B j (selected sourcePoint) = factor j (Pi.π A (choose j) sourcePoint) at hj
    rw [hj, sourcePoint, compatible, Types.pi_lift_π_apply, Types.pi_lift_π_apply]
    rfl
  exact ConcreteCategory.congr_hom h PUnit.unit

private theorem positive_mixed : coord (V false) 3 2 0 (Pi.π B false (selected sourcePoint)) *
    coord (V false) 3 2 1 (Pi.π B false (selected sourcePoint)) = 48 := by
  rw [positive_coord, positive_coord]
  rfl

example : coord (V false) 3 2 0 (Pi.π B false (selected sourcePoint)) *
    coord (V false) 3 2 1 (Pi.π B false (selected sourcePoint)) ≠ 0 := by
  rw [positive_mixed]
  decide

private abbrev carrierMap := indexedRingFactorMap id (fun j ↦ p (choose j) ≫ ringMap j) q hq
private abbrev sourceIso := indexedProductRingIso 3 2 p hp
private abbrev targetIso := indexedProductRingIso 3 2 q hq
private abbrev carrierInput := sourceIso.inv sourcePoint
private abbrev carrierOutput := targetIso.hom (map 3 2 carrierMap carrierInput)

-- Read the carrier lift by the original inverse comparison and its actual fan leg.
private lemma carrier_coord (j : Bool) (i : Fin 2) :
    coord (V j) 3 2 i (Pi.π B j (targetIso.hom (map 3 2 carrierMap carrierInput))) =
      reduce j (value false i) := by
  have ht := indexedProductRingIso_hom_π 3 2 q hq j
  have e := ConcreteCategory.congr_hom ht (map 3 2 carrierMap carrierInput)
  change Pi.π B j (targetIso.hom (map 3 2 carrierMap carrierInput)) =
    map 3 2 (q j) (map 3 2 carrierMap carrierInput) at e
  rw [e]
  have hmap := ConcreteCategory.congr_hom (map_coord 3 2 (q j) i) (map 3 2 carrierMap carrierInput)
  change coord (V j) 3 2 i (map 3 2 (q j) (map 3 2 carrierMap carrierInput)) =
    (q j).hom (coord Q.X 3 2 i (map 3 2 carrierMap carrierInput)) at hmap
  rw [hmap]
  have h := ConcreteCategory.congr_hom (map_coord 3 2 carrierMap i) carrierInput
  change coord Q.X 3 2 i (map 3 2 carrierMap carrierInput) =
    carrierMap.hom (coord P.X 3 2 i carrierInput) at h
  rw [h]
  have hj : carrierMap.hom ≫ (q j).hom = (p (choose j) ≫ ringMap j).hom :=
    Fan.IsLimit.fac hq _ j
  change ((carrierMap.hom ≫ (q j).hom) (coord P.X 3 2 i carrierInput)) = _
  rw [hj]
  have hs := ConcreteCategory.congr_hom (indexedProductRingIso_inv_coord_proj 3 2 p hp i (choose j))
    sourcePoint
  change (p (choose j)).hom (coord P.X 3 2 i carrierInput) =
    coord C 3 2 i (Pi.π A (choose j) sourcePoint) at hs
  change reduce j ((p (choose j)).hom (coord P.X 3 2 i carrierInput)) = _
  rw [hs, Types.pi_lift_π_apply]
  exact congrArg (reduce j) (tuple_coord false i)

example : coord (V false) 3 2 0 (Pi.π B false carrierOutput) *
    coord (V false) 3 2 1 (Pi.π B false carrierOutput) = 48 := by
  rw [carrier_coord, carrier_coord]
  rfl

-- Each factor is individually liftable, but their required residues are incompatible.
example (j : Bool) : Pi.π B j incompatible ∈ Set.range (factor j) := by
  refine ⟨tuple j PUnit.unit, ?_⟩
  rw [incompatible, Types.pi_lift_π_apply]
  rfl

example : incompatible ∉ Set.range selected := by
  rintro ⟨x, hx⟩
  let c := coord C 3 2 0 (Pi.π A 0 x)
  have readBad (j : Bool) : reduce j c = reduce j (value j 0) := by
    have h := selected_coord x j 0
    rw [hx, incompatible, Types.pi_lift_π_apply] at h
    change coord (V j) 3 2 0 (factor j (tuple j PUnit.unit)) = reduce j c at h
    rw [factor_coord, tuple_coord] at h
    exact h.symm
  let down : ZMod 64 →+* ZMod 32 := ZMod.castHom (by decide : 32 ∣ 64) _
  have down_eq : down (reduce false c) = reduce true c :=
    RingHom.congr_fun (ZMod.castHom_comp (by decide : 32 ∣ 64) (by decide : 64 ∣ 256)) c
  have h64 : reduce false c = 4 := readBad false
  have h32 : reduce true c = 8 := readBad true
  rw [h64, h32] at down_eq
  exact (by decide : (4 : ZMod 32) ≠ 8) down_eq

private abbrev EmptyFactors : PEmpty.{1} → Type := fun _ ↦ D C
private abbrev emptySelect : (∏ᶜ A) ⟶ ∏ᶜ EmptyFactors :=
  Pi.map' (fun j : PEmpty.{1} ↦ PEmpty.elim j) (fun j ↦ PEmpty.elim j)
private abbrev emptyTuple : T ⟶ ∏ᶜ EmptyFactors := Pi.lift (fun j ↦ PEmpty.elim j)

-- An independently supplied native source tuple projects to the canonical empty product.
example : emptySelect sourcePoint = emptyTuple PUnit.unit := by
  let l : T ⟶ ∏ᶜ EmptyFactors := ↾fun _ ↦ emptySelect sourcePoint
  have h : l = emptyTuple := by
    apply Pi.hom_ext
    intro j
    exact PEmpty.elim j
  exact ConcreteCategory.congr_hom h PUnit.unit

end HigherTupleIndexedProductCommonPreimageTest
