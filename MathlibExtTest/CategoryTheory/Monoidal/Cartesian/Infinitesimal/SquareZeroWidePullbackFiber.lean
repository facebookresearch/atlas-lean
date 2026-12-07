/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! Two different residue rings carry distinct square-zero lifts of `2` modulo four. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWidePullbackFiberTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev B := ZMod 4
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A

private def internal {A A' : Type} [Ring A] [Ring A'] (f : A →+* A') : A ⟶ A' := ↾fun x ↦ f x

private instance {A A' : Type} [Ring A] [Ring A'] (f : A →+* A') : IsRingHom (internal f) where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2)

section Model

variable {J : Type} {A : J → Type} [∀ j, Ring (A j)] (f : ∀ j, A j →+* B)

private def compatibleRing : Subring (B × (∀ j, A j)) where
  carrier := {x | ∀ j, f j (x.2 j) = x.1}
  zero_mem' j := (f j).map_zero
  one_mem' j := (f j).map_one
  add_mem' {x y} hx hy j := by
    change f j (x.2 j + y.2 j) = x.1 + y.1
    rw [map_add, hx j, hy j]
  mul_mem' {x y} hx hy j := by
    change f j (x.2 j * y.2 j) = x.1 * y.1
    rw [map_mul, hx j, hy j]
  neg_mem' {x} hx j := by
    change f j (-x.2 j) = -x.1
    rw [map_neg, hx j]

private abbrev P := ↥(compatibleRing f)

private def baseRing : P f →+* B where
  toFun x := x.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def factorRing (j : J) : P f →+* A j where
  toFun x := x.val.2 j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev b := internal (baseRing f)
private abbrev p (j : J) := internal (factorRing f j)
private abbrev a (j : J) := internal (f j)
private theorem compatible (j : J) : p f j ≫ a f j = b f :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property j

private def carrierLimit : IsLimit (WidePullbackCone.mk (b f) (p f) (compatible f)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    fun j ↦ congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hb)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ A j ↦ k x) (hp j))

private abbrev arrows (j : J) := map (a f j)
private abbrev comparison := diskWidePullbackIso (compatible f) (carrierLimit f)

end Model

private def point {A : Type} [Ring A] (x : A) (hx : x * x = 0) : T ⟶ D A :=
  lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ fun _ ↦ hx)

private theorem pointRead {A : Type} [Ring A] (x : A) (hx : x * x = 0) :
    point x hx ≫ ι A = ↾fun _ ↦ x := by unfold point; rw [lift_ι]

private theorem twoSq : (2 : B) * 2 = 0 := by decide
private def basePoint : T ⟶ D B := point 2 twoSq

private abbrev A : Bool → Type
  | false => ZMod 36
  | true => ZMod 100
private instance (j : Bool) : Ring (A j) := by
  cases j
  · exact inferInstanceAs (Ring (ZMod 36))
  · exact inferInstanceAs (Ring (ZMod 100))
private def reduction (j : Bool) : A j →+* B := by
  cases j
  · exact ZMod.castHom (by decide : 4 ∣ 36) B
  · exact ZMod.castHom (by decide : 4 ∣ 100) B

private def forwardValue (j : Bool) : A j := by
  cases j
  · exact 6
  · exact 10
private def inverseValue (j : Bool) : A j := by
  cases j
  · exact 30
  · exact 90
private theorem forwardSq (j : Bool) : forwardValue j * forwardValue j = 0 := by
  cases j <;> decide
private theorem inverseSq (j : Bool) : inverseValue j * inverseValue j = 0 := by
  cases j <;> decide
private theorem forwardOK (j : Bool) : reduction j (forwardValue j) = 2 := by cases j <;> decide
private theorem inverseOK (j : Bool) : reduction j (inverseValue j) = 2 := by cases j <;> decide

private def supplied : P reduction := ⟨(2, forwardValue), forwardOK⟩
private theorem suppliedSq : supplied * supplied = 0 :=
  Subtype.ext (Prod.ext twoSq (funext forwardSq))
private def source : {x : T ⟶ D (P reduction) // x ≫ map (b reduction) = basePoint} :=
  ⟨point supplied suppliedSq, by
    apply firstOrderInfinitesimals.hom_ext
    rw [Category.assoc, map_ι, ← Category.assoc, pointRead, basePoint, pointRead]
    rfl⟩

private def family (j : Bool) : {y : T ⟶ D (A j) // y ≫ map (a reduction j) = basePoint} :=
  ⟨point (inverseValue j) (inverseSq j), by
    apply firstOrderInfinitesimals.hom_ext
    rw [Category.assoc, map_ι, ← Category.assoc, pointRead, basePoint, pointRead]
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ inverseOK j⟩

private abbrev equiv := diskWidePullbackFiberEquiv (compatible reduction)
  (carrierLimit reduction) basePoint

private theorem forwardRead (j : Bool) : ((equiv source j).val ≫ ι (A j)) PUnit.unit =
    forwardValue j := by
  change (source.val ≫ (comparison reduction).hom ≫ WidePullback.π (arrows reduction) j ≫
    ι (A j)) PUnit.unit = _
  rw [diskWidePullbackIso_hom_π_assoc, map_ι, ← Category.assoc, show source.val =
    point supplied suppliedSq from rfl, pointRead]
  rfl

example : ((equiv source false).val ≫ ι (A false)) PUnit.unit = (6 : ZMod 36) ∧
    ((equiv source true).val ≫ ι (A true)) PUnit.unit = (10 : ZMod 100) :=
  ⟨forwardRead false, forwardRead true⟩

private def nativeLift : T ⟶ widePullback (D B) (fun j ↦ D (A j)) (arrows reduction) :=
  WidePullback.lift basePoint (fun j ↦ (family j).val) (fun j ↦ (family j).property)

private theorem inverseRead (j : Bool) :
    ((equiv.symm family).val ≫ ι (P reduction) ≫ p reduction j) PUnit.unit = inverseValue j := by
  change ((nativeLift ≫ (comparison reduction).inv) ≫ ι (P reduction) ≫
    p reduction j) PUnit.unit = _
  rw [Category.assoc, diskWidePullbackIso_inv_π, nativeLift, WidePullback.lift_π_assoc]
  change (point (inverseValue j) (inverseSq j) ≫ ι (A j)) PUnit.unit = _
  rw [pointRead]
  rfl

example : ((equiv.symm family).val ≫ ι (P reduction) ≫ p reduction false) PUnit.unit =
      (30 : ZMod 36) ∧
    ((equiv.symm family).val ≫ ι (P reduction) ≫ p reduction true) PUnit.unit =
      (90 : ZMod 100) := ⟨inverseRead false, inverseRead true⟩

private abbrev emptyReduction (_ : Fin 0) := ZMod.castHom (by decide : 4 ∣ 36) B
private def emptyFamily (j : Fin 0) :
    {y : T ⟶ D (ZMod 36) // y ≫ map (a emptyReduction j) = basePoint} := isEmptyElim j

private abbrev emptyEquiv := diskWidePullbackFiberEquiv (compatible emptyReduction)
  (carrierLimit emptyReduction) basePoint

example : ((emptyEquiv.symm emptyFamily).val ≫ ι (P emptyReduction) ≫
    b emptyReduction) PUnit.unit = 2 := by
  let m := WidePullback.lift basePoint (fun j ↦ (emptyFamily j).val)
    (fun j ↦ (emptyFamily j).property)
  change ((m ≫ (comparison emptyReduction).inv) ≫ ι (P emptyReduction) ≫
    b emptyReduction) PUnit.unit = 2
  rw [Category.assoc, diskWidePullbackIso_inv_base]
  have hm : m ≫ WidePullback.base (arrows emptyReduction) = basePoint :=
    WidePullback.lift_base _ _ _ _
  rw [← Category.assoc, hm, basePoint, pointRead]
  rfl

example : Unique {x : T ⟶ D (P emptyReduction) // x ≫ map (b emptyReduction) = basePoint} :=
  diskWidePullbackFiberUnique (compatible emptyReduction) (carrierLimit emptyReduction) basePoint

end SquareZeroWidePullbackFiberTest
