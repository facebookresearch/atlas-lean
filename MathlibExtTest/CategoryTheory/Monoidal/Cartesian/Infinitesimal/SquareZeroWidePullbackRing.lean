/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
Three copies of `ZMod 36` map to `ZMod 4`. The square-zero coordinates `6`, `18`, and `30`
all map to `2`, and the disk comparison retains both this base value and the three factors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj CommRingObj

namespace SquareZeroWidePullbackRingTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B := ZMod 4
private abbrev F := ZMod 36
private abbrev J := Fin 3
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A
private abbrev reduction : F →+* B := ZMod.castHom (by decide : 4 ∣ 36) B

private def compatibleRing : Subring (B × (J → F)) where
  carrier := {x | ∀ j, reduction (x.2 j) = x.1}
  zero_mem' j := reduction.map_zero
  one_mem' j := reduction.map_one
  add_mem' {a b} ha hb j := by
    change reduction (a.2 j + b.2 j) = a.1 + b.1
    rw [map_add, ha j, hb j]
  mul_mem' {a b} ha hb j := by
    change reduction (a.2 j * b.2 j) = a.1 * b.1
    rw [map_mul, ha j, hb j]
  neg_mem' {a} ha j := by
    change reduction (-a.2 j) = -a.1
    rw [map_neg, ha j]

private abbrev P := ↥compatibleRing

private def baseRing : P →+* B where
  toFun x := x.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def factorRing (j : J) : P →+* F where
  toFun x := x.val.2 j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def internal {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') : A ⟶ A' :=
  ↾fun x ↦ f x

private instance {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') :
    IsRingHom (internal f) where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2)

private abbrev arrow (_ : J) := internal reduction
private abbrev b := internal baseRing
private abbrev leg (j : J) := internal (factorRing j)
private theorem compatible (j : J) : leg j ≫ arrow j = b :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property j

private def carrierLimit : IsLimit (WidePullbackCone.mk b leg compatible) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    fun j ↦ congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hm hp
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hm)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ F ↦ k x) (hp j))

private def value (j : J) : F := if j = 0 then 6 else if j = 1 then 18 else 30
private theorem value_sq (j : J) : value j * value j = 0 := by fin_cases j <;> decide
private theorem value_base (j : J) : reduction (value j) = 2 := by fin_cases j <;> decide
private theorem two_sq : (2 : B) * 2 = 0 := by decide
private def coordinated : P := ⟨(2, value), value_base⟩
private theorem coordinated_sq : coordinated * coordinated = 0 :=
  Subtype.ext (Prod.ext two_sq (funext value_sq))

private def point {A : Type} [CommRing A] (x : A) (hx : x * x = 0) : T ⟶ D A :=
  lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ fun _ ↦ hx)

private abbrev diskArrows (j : J) := map (arrow j)
private abbrev Q := widePullback (D B) (fun _ : J ↦ D F) diskArrows
private abbrev qb := WidePullback.base diskArrows
private abbrev qp := WidePullback.π diskArrows
private abbrev comparison : D P ≅ Q := diskWidePullbackIso compatible carrierLimit
private def source := point coordinated coordinated_sq
private def basePoint := point 2 two_sq
private def factorPoint (j : J) := point (value j) (value_sq j)

private theorem diskCompatible (j : J) : factorPoint j ≫ diskArrows j = basePoint := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, factorPoint, basePoint, point, lift_ι, lift_ι_assoc]
  apply ConcreteCategory.hom_ext
  intro t
  exact value_base j

private def target : T ⟶ Q := WidePullback.lift basePoint factorPoint diskCompatible

-- Read the actual forward arrow by unfolding the native wide pullback lift.
private theorem forwardBase : source ≫ comparison.hom ≫ qb ≫ ι B = ↾fun _ ↦ 2 := by
  change source ≫ wideDiskForward compatible ≫ qb ≫ ι B = _
  rw [wideDiskForward, WidePullback.lift_base_assoc, map, lift_ι]
  simp only [source, point, lift_ι_assoc]
  rfl

private theorem forwardFactor (j : J) : source ≫ comparison.hom ≫ qp j ≫ ι F =
    ↾fun _ ↦ value j := by
  change source ≫ wideDiskForward compatible ≫ qp j ≫ ι F = _
  rw [wideDiskForward, WidePullback.lift_π_assoc, map, lift_ι]
  simp only [source, point, lift_ι_assoc]
  rfl

-- Read the carrier lift in the actual inverse using the supplied cone's defining maps.
private theorem inverseValue : ((ι P (comparison.inv (target PUnit.unit))) : P).val =
    (2, value) := by
  have hback : comparison.inv ≫ ι P = wideCarrierCoordinate compatible carrierLimit := by
    change wideDiskBackward compatible carrierLimit ≫ ι P = _
    rw [wideDiskBackward, lift_ι]
  have hraw := congrArg (fun k : Q ⟶ P ↦ (k (target PUnit.unit)).val) hback
  change (ι P (comparison.inv (target PUnit.unit))).val =
    (ι B (qb (target PUnit.unit)), fun j ↦ ι F (qp j (target PUnit.unit))) at hraw
  refine hraw.trans (Prod.ext ?_ (funext fun j ↦ ?_))
  · have ht : target ≫ qb ≫ ι B = ↾fun _ ↦ 2 := by
      rw [target, WidePullback.lift_base_assoc, basePoint, point, lift_ι]
    exact congrArg (fun k : T ⟶ B ↦ k PUnit.unit) ht
  · have ht : target ≫ qp j ≫ ι F = ↾fun _ ↦ value j := by
      rw [target, WidePullback.lift_π_assoc, factorPoint, point, lift_ι]
    exact congrArg (fun k : T ⟶ F ↦ k PUnit.unit) ht

example : ι B (qb (comparison.hom (source PUnit.unit))) = 2 ∧
    ι F (qp 0 (comparison.hom (source PUnit.unit))) = 6 ∧
    ι F (qp 1 (comparison.hom (source PUnit.unit))) = 18 ∧
    ι F (qp 2 (comparison.hom (source PUnit.unit))) = 30 := by
  exact ⟨congrArg (fun k : T ⟶ B ↦ k PUnit.unit) forwardBase,
    congrArg (fun k : T ⟶ F ↦ k PUnit.unit) (forwardFactor 0),
    congrArg (fun k : T ⟶ F ↦ k PUnit.unit) (forwardFactor 1),
    congrArg (fun k : T ⟶ F ↦ k PUnit.unit) (forwardFactor 2)⟩

example : baseRing (ι P (comparison.inv (target PUnit.unit))) = 2 ∧
    factorRing 0 (ι P (comparison.inv (target PUnit.unit))) = 6 ∧
    factorRing 1 (ι P (comparison.inv (target PUnit.unit))) = 18 ∧
    factorRing 2 (ι P (comparison.inv (target PUnit.unit))) = 30 :=
  ⟨congrArg Prod.fst inverseValue, congrArg (fun x ↦ x.2 0) inverseValue,
    congrArg (fun x ↦ x.2 1) inverseValue, congrArg (fun x ↦ x.2 2) inverseValue⟩

private abbrev emptyArrow (_ : Fin 0) := internal reduction
private abbrev emptyComparison := emptyDiskWidePullbackIso emptyArrow

example : ι B (emptyComparison.hom (emptyComparison.inv (basePoint PUnit.unit))) = 2 := by
  have ht : emptyComparison.inv ≫ emptyComparison.hom = 𝟙 (D B) := by
    unfold emptyComparison emptyDiskWidePullbackIso
    exact WidePullback.lift_base _ _ _ _
  have hx := congrArg (fun k : D B ⟶ D B ↦ ι B (k (basePoint PUnit.unit))) ht
  refine hx.trans ?_
  have hb : basePoint ≫ ι B = ↾fun _ ↦ 2 := by rw [basePoint, point, lift_ι]
  exact congrArg (fun k : T ⟶ B ↦ k PUnit.unit) hb

end SquareZeroWidePullbackRingTest
