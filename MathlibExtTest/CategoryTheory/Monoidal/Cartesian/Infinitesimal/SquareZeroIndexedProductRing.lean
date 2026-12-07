/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! Three different rings give independently chosen coordinates of an indexed disk product. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj CommRingObj RingObj DualNumber

namespace SquareZeroIndexedProductRingTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := DualNumber (ZMod 2)
private abbrev B := DualNumber (ZMod 3)
private abbrev E := DualNumber A
private inductive Index
  | left | middle | right

private abbrev R : Index → Type
  | .left => A
  | .middle => B
  | .right => E

private instance (i : Index) : CommRing (R i) :=
  match i with
  | .left => (inferInstance : CommRing A)
  | .middle => (inferInstance : CommRing B)
  | .right => (inferInstance : CommRing E)

private abbrev P := ∀ i, R i
private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A
private abbrev Q := ∏ᶜ fun i ↦ D (R i)
private abbrev p (i : Index) : P ⟶ R i := ↾fun x ↦ x i
private instance (i : Index) : IsRingHom (p i) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def hp : IsLimit (Fan.mk P p) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun x i ↦ s.proj i x) (fun _ _ ↦ rfl) (fun s m hm ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (hm i) x)

private abbrev iso : D P ≅ Q := indexedProductDiskIso p hp
private abbrev pick (i : Index) : Q ⟶ D (R i) := Pi.π (fun j ↦ D (R j)) i

private def xval : (i : Index) → R i
  | .left => (TrivSqZeroExt.inr 1 : A)
  | .middle => (TrivSqZeroExt.inr 2 : B)
  | .right => (TrivSqZeroExt.inr 1 : E)
private def yval : (i : Index) → R i
  | .left => (0 : A)
  | .middle => (TrivSqZeroExt.inr 1 : B)
  | .right => (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1) : E)
private theorem xsq (i : Index) : xval i * xval i = 0 := by
  cases i
  · exact TrivSqZeroExt.inr_mul_inr (ZMod 2) 1 1
  · exact TrivSqZeroExt.inr_mul_inr (ZMod 3) 2 2
  · exact TrivSqZeroExt.inr_mul_inr A 1 1
private abbrev eps : A := TrivSqZeroExt.inr 1
private abbrev inner : E := TrivSqZeroExt.inl eps
private abbrev outer : E := TrivSqZeroExt.inr 1

private theorem innerSquare : inner * inner = 0 :=
  (TrivSqZeroExt.inl_mul_inl (M := A) eps eps).trans
    ((congrArg (fun x : A ↦ (TrivSqZeroExt.inl x : E))
      (TrivSqZeroExt.inr_mul_inr (ZMod 2) 1 1)).trans (TrivSqZeroExt.inl_zero A))

private theorem ysq (i : Index) : yval i * yval i = 0 := by
  cases i
  · exact zero_mul (0 : A)
  · exact TrivSqZeroExt.inr_mul_inr (ZMod 3) 1 1
  · exact innerSquare

private def raw (b : Bool) : P := if b then xval else yval
private def coordinateMap : Bool ⟶ P := ↾raw
private theorem raw_sq (b : Bool) : raw b * raw b = 0 := by
  funext i
  cases b
  · exact ysq i
  · exact xsq i
private def direct : Bool ⟶ D P := firstOrderInfinitesimals.lift coordinateMap
  (ConcreteCategory.hom_ext _ _ raw_sq)

-- Read the product of disks directly from an independently supplied product-ring point.
private theorem read_forward (i : Index) (b : Bool) :
    ι (R i) (pick i (iso.hom (direct b))) = raw b i := by
  have h : iso.hom = Pi.lift (fun i ↦ map (p i)) := rfl
  rw [h, Types.pi_lift_π_apply]
  have e := ConcreteCategory.congr_hom (map_ι (p i)) (direct b)
  have e' := ConcreteCategory.congr_hom (firstOrderInfinitesimals.lift_ι coordinateMap
    (ConcreteCategory.hom_ext _ _ raw_sq)) b
  exact e.trans (congrArg (fun z : P ↦ z i) e')

private def factor (i : Index) : Bool ⟶ D (R i) := firstOrderInfinitesimals.lift
  (↾fun b ↦ raw b i) (ConcreteCategory.hom_ext _ _ (fun b ↦ congrFun (raw_sq b) i))
private def independent : Bool ⟶ Q := Pi.lift factor

-- Assemble actual independent factor disk maps, without a comparison round trip.
private theorem read_inverse (i : Index) (b : Bool) :
    (ι P (iso.inv (independent b))) i = raw b i := by
  let f : Q ⟶ P := indexedDiskCoordinate p hp
  have hsq : f * f = 0 := indexedDiskCoordinate_sq p hp
  have hcoord : iso.inv ≫ ι P = f := firstOrderInfinitesimals.lift_ι f hsq
  have hproj : f ≫ p i = pick i ≫ ι (R i) := Fan.IsLimit.fac hp _ i
  have e := ConcreteCategory.congr_hom ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun g : Q ⟶ P ↦ g ≫ p i) hcoord).trans hproj)) (independent b)
  change (ι P (iso.inv (independent b))) i = ι (R i) (pick i (independent b)) at e
  rw [e]
  change ι (R i) (pick i (Pi.lift factor b)) = _
  rw [Types.pi_lift_π_apply]
  exact ConcreteCategory.congr_hom (firstOrderInfinitesimals.lift_ι
    (↾fun x : Bool ↦ raw x i) (ConcreteCategory.hom_ext _ _ (fun x ↦ congrFun (raw_sq x) i))) b

example : (ι (R .left) (pick .left (iso.hom (direct true))) : A).snd = 1 ∧
    (ι (R .middle) (pick .middle (iso.hom (direct true))) : B).snd = 2 ∧
    (ι (R .right) (pick .right (iso.hom (direct true))) : E).snd = 1 := by
  rw [read_forward, read_forward, read_forward]
  exact ⟨rfl, rfl, rfl⟩

private abbrev flip : Bool ⟶ Bool := ↾Bool.not

-- This precomposition exchanges stages and gives different native inverse coordinates.
example : ((ι P ((flip ≫ independent ≫ iso.inv) true)) .left : A) = 0 ∧
    ((ι P ((flip ≫ independent ≫ iso.inv) true)) .middle : B).snd = 1 ∧
    (((ι P ((flip ≫ independent ≫ iso.inv) true)) .right : E).fst : A).snd = 1 := by
  change (ι P (iso.inv (independent false)) .left : A) = 0 ∧
    (ι P (iso.inv (independent false)) .middle : B).snd = 1 ∧
    ((ι P (iso.inv (independent false)) .right : E).fst : A).snd = 1
  rw [read_inverse, read_inverse, read_inverse]
  exact ⟨rfl, rfl, rfl⟩

example : multiply P ≫ iso.hom = (iso.hom ⊗ₘ iso.hom) ≫
    Pi.lift (fun i ↦ (pick i ⊗ₘ pick i) ≫ multiply (R i)) :=
  multiply_indexedProductDiskIso_hom p hp

private theorem mixed : (outer * inner).snd.snd = 1 := by
  have h : outer * inner = (TrivSqZeroExt.inr eps : E) := calc
    outer * inner = inner * outer := mul_comm outer inner
    _ = TrivSqZeroExt.inr (eps • (1 : A)) := TrivSqZeroExt.inl_mul_inr eps 1
    _ = TrivSqZeroExt.inr eps := congrArg TrivSqZeroExt.inr (mul_one eps)
  exact congrArg (fun z : E ↦ z.snd.snd) h

private theorem mixed_right : ((xval .right * yval .right : E).snd : A).snd = 1 := mixed

private theorem productCoordinate (z : D P) (i : Index) :
    ι (R i) (pick i (iso.hom z)) = (ι P z) i := by
  change ι (R i) (pick i (Pi.lift (fun i ↦ map (p i)) z)) = _
  rw [Types.pi_lift_π_apply]
  exact ConcreteCategory.congr_hom (map_ι (p i)) z

private theorem directCoordinate (b : Bool) : ι P (direct b) = raw b :=
  ConcreteCategory.congr_hom (firstOrderInfinitesimals.lift_ι coordinateMap
    (ConcreteCategory.hom_ext _ _ raw_sq)) b

-- Multiply in the product disk and independently in the selected factor disk.
example : ((ι (R .right) (pick .right (iso.hom (multiply P (direct true, direct false))))).snd :
        A).snd = 1 ∧
    ((ι (R .right) (multiply (R .right)
      (pick .right (independent true), pick .right (independent false)))).snd : A).snd = 1 := by
  constructor
  · rw [productCoordinate]
    have h := ConcreteCategory.congr_hom (multiply_ι P) ((direct true, direct false) : D P ⊗ D P)
    change ι P (multiply P (direct true, direct false)) =
      ι P (direct true) * ι P (direct false) at h
    rw [h, directCoordinate, directCoordinate]
    exact mixed_right
  · have h := ConcreteCategory.congr_hom (multiply_ι (R .right))
      ((pick .right (independent true), pick .right (independent false)) : D E ⊗ D E)
    change ι E (multiply E (pick .right (independent true), pick .right (independent false))) =
      ι E (pick .right (independent true)) * ι E (pick .right (independent false)) at h
    change ((ι E (multiply E (pick .right (independent true),
      pick .right (independent false)))).snd : A).snd = _
    rw [h]
    have read (b : Bool) : ι E (pick .right (independent b)) = raw b .right := by
      change ι (R .right) (pick .right (Pi.lift factor b)) = _
      rw [Types.pi_lift_π_apply]
      exact ConcreteCategory.congr_hom (firstOrderInfinitesimals.lift_ι
        (↾fun x : Bool ↦ raw x .right)
        (ConcreteCategory.hom_ext _ _ (fun x ↦ congrFun (raw_sq x) .right))) b
    rw [read, read]
    exact mixed_right

private def componentMultiply : Q ⊗ Q ⟶ Q :=
  Pi.lift (fun i ↦ (pick i ⊗ₘ pick i) ≫ multiply (R i))

-- Read the mixed coefficient through the tensor of comparisons and the indexed multiplication.
example :
    ((ι (R .right) (pick .right (((iso.hom ⊗ₘ iso.hom) ≫ componentMultiply)
      (direct true, direct false)))).snd : A).snd = 1 := by
  let z : Q ⊗ Q := (iso.hom ⊗ₘ iso.hom) (direct true, direct false)
  change ((ι (R .right) (pick .right (componentMultiply z))).snd : A).snd = 1
  unfold componentMultiply
  rw [Types.pi_lift_π_apply]
  let x := pick .right (iso.hom (direct true))
  let y := pick .right (iso.hom (direct false))
  change ((ι E (multiply E (x, y))).snd : A).snd = 1
  have hm := ConcreteCategory.congr_hom (multiply_ι E) ((x, y) : D E ⊗ D E)
  change ι E (multiply E (x, y)) = ι E x * ι E y at hm
  rw [hm]
  have mapCoord (i : Index) (b : Bool) : ι (R i) (map (p i) (direct b)) = raw b i :=
    (ConcreteCategory.congr_hom (map_ι (p i)) (direct b)).trans
      (congrArg (fun z : P ↦ z i) (directCoordinate b))
  have hx : ι E x = outer := by
    change ι (R .right) (pick .right (Pi.lift (fun i ↦ map (p i)) (direct true))) = _
    rw [Types.pi_lift_π_apply]
    exact mapCoord .right true
  have hy : ι E y = inner := by
    change ι (R .right) (pick .right (Pi.lift (fun i ↦ map (p i)) (direct false))) = _
    rw [Types.pi_lift_π_apply]
    exact mapCoord .right false
  rw [hx, hy]
  have h : outer * inner = (TrivSqZeroExt.inr eps : E) := calc
    outer * inner = inner * outer := mul_comm outer inner
    _ = TrivSqZeroExt.inr (eps • (1 : A)) := TrivSqZeroExt.inl_mul_inr eps 1
    _ = TrivSqZeroExt.inr eps := congrArg TrivSqZeroExt.inr (mul_one eps)
  exact congrArg (fun w : E ↦ w.snd.snd) h

private abbrev EmptyCarrier := PEmpty.{1} → A
private abbrev emptyProjection (i : PEmpty.{1}) : EmptyCarrier ⟶ A := PEmpty.elim i
private instance (i : PEmpty.{1}) : IsRingHom (emptyProjection i) := PEmpty.elim i
private def emptyFan : IsLimit (Fan.mk EmptyCarrier emptyProjection) :=
  Fan.IsLimit.mk _ (fun _ ↦ ↾fun _ i ↦ PEmpty.elim i)
    (fun _ i ↦ PEmpty.elim i) (fun _ _ _ ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      funext i
      exact PEmpty.elim i)

-- The native comparison has exactly one possible disk point for the empty product.
example : Unique (D EmptyCarrier) := by
  let e := indexedProductDiskIso emptyProjection emptyFan
  let init : PUnit ⟶ (∏ᶜ fun _ : PEmpty.{1} ↦ D A) := Pi.lift (fun i ↦ PEmpty.elim i)
  let center := init PUnit.unit
  refine ⟨⟨e.inv center⟩, fun z ↦ e.toEquiv.injective ?_⟩
  change e.hom z = e.hom (e.inv center)
  let u : PUnit ⟶ (∏ᶜ fun _ : PEmpty.{1} ↦ D A) := ↾fun _ ↦ e.hom z
  let v : PUnit ⟶ (∏ᶜ fun _ : PEmpty.{1} ↦ D A) := ↾fun _ ↦ e.hom (e.inv center)
  have h : u = v := Pi.hom_ext _ _ (fun i ↦ PEmpty.elim i)
  exact ConcreteCategory.congr_hom h PUnit.unit

end SquareZeroIndexedProductRingTest
