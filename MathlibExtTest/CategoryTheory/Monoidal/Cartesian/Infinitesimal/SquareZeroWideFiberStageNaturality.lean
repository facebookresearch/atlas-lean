/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFiberStageNaturality
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Swapping the Boolean stage swaps the base values `0` and `2` modulo four, and the
factor lifts in `ZMod 36`. Even the empty wide pullback retains the moved base point.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWideFiberStageNaturalityTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev B := ZMod 4
private abbrev F := ZMod 36
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A
private abbrev red : F →+* B := ZMod.castHom (by decide : 4 ∣ 36) B
private abbrev flip : Bool ⟶ Bool := ↾Bool.not

private abbrev internal {A A' : Type} [Ring A] [Ring A'] (f : A →+* A') : A ⟶ A' := ↾f
private instance {A A' : Type} [Ring A] [Ring A'] (f : A →+* A') : IsRingHom (internal f) where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2)

private def compatibleRing (J : Type) : Subring (B × (J → F)) where
  carrier := {x | ∀ j, red (x.2 j) = x.1}
  zero_mem' _ := red.map_zero
  one_mem' _ := red.map_one
  add_mem' {x y} hx hy j := by
    change red (x.2 j + y.2 j) = x.1 + y.1
    rw [map_add, hx j, hy j]
  mul_mem' {x y} hx hy j := by
    change red (x.2 j * y.2 j) = x.1 * y.1
    rw [map_mul, hx j, hy j]
  neg_mem' {x} hx j := by
    change red (-x.2 j) = -x.1
    rw [map_neg, hx j]

private abbrev P (J : Type) := ↥(compatibleRing J)
private def baseRing (J : Type) : P J →+* B where
  toFun x := x.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
private def factorRing {J : Type} (j : J) : P J →+* F where
  toFun x := x.val.2 j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev b (J : Type) := internal (baseRing J)
private abbrev p {J : Type} (j : J) := internal (factorRing j)
private abbrev f {J : Type} (_ : J) := internal red
private theorem compatible (J : Type) (j : J) : p j ≫ f j = b J :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property j
private def carrierLimit (J : Type) : IsLimit (WidePullbackCone.mk (b J) p (compatible J)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    fun j ↦ congrArg (fun g : s.pt ⟶ B ↦ g x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun g : s.pt ⟶ B ↦ g x) hb)
      (funext fun j ↦ congrArg (fun g : s.pt ⟶ F ↦ g x) (hp j))

private abbrev arrows (J : Type) (j : J) := map (f j)
private abbrev comparison (J : Type) := diskWidePullbackIso (compatible J) (carrierLimit J)

private def point {A : Type} [Ring A] (x : Bool → A) (hx : ∀ t, x t * x t = 0) : Bool ⟶ D A :=
  lift (↾x) (ConcreteCategory.hom_ext _ _ hx)
private theorem pointRead {A : Type} [Ring A] (x : Bool → A) (hx : ∀ t, x t * x t = 0) (t : Bool) :
    ι A (point x hx t) = x t :=
  ConcreteCategory.congr_hom (lift_ι (↾x) (ConcreteCategory.hom_ext _ _ hx)) t

private def baseValue (t : Bool) : B := if t then 2 else 0
private theorem baseSq (t : Bool) : baseValue t * baseValue t = 0 := by cases t <;> decide
private abbrev basePoint := point baseValue baseSq
private def forwardValue (t j : Bool) : F :=
  if t then (if j then 30 else 6) else (if j then 24 else 12)
private def inverseValue (t j : Bool) : F :=
  if t then (if j then 18 else 30) else (if j then 12 else 24)
private theorem forwardSq (t j : Bool) : forwardValue t j * forwardValue t j = 0 := by
  cases t <;> cases j <;> decide
private theorem inverseSq (t j : Bool) : inverseValue t j * inverseValue t j = 0 := by
  cases t <;> cases j <;> decide
private theorem forwardBase (t j : Bool) : red (forwardValue t j) = baseValue t := by
  cases t <;> cases j <;> decide
private theorem inverseBase (t j : Bool) : red (inverseValue t j) = baseValue t := by
  cases t <;> cases j <;> decide

private def carrierPoint (t : Bool) : P Bool := ⟨(baseValue t, forwardValue t), forwardBase t⟩
private theorem carrierSq (t : Bool) : carrierPoint t * carrierPoint t = 0 :=
  Subtype.ext (Prod.ext (baseSq t) (funext (forwardSq t)))
private def source : {x : Bool ⟶ D (P Bool) // x ≫ map (b Bool) = basePoint} := by
  refine ⟨point carrierPoint carrierSq, ?_⟩
  apply firstOrderInfinitesimals.hom_ext
  apply ConcreteCategory.hom_ext
  intro t
  exact (ConcreteCategory.congr_hom (map_ι (b Bool)) _).trans
    ((congrArg (b Bool) (pointRead carrierPoint carrierSq t)).trans (pointRead _ baseSq t).symm)

private def family (j : Bool) : {y : Bool ⟶ D F // y ≫ map (f j) = basePoint} := by
  refine ⟨point (fun t ↦ inverseValue t j) (fun t ↦ inverseSq t j), ?_⟩
  apply firstOrderInfinitesimals.hom_ext
  apply ConcreteCategory.hom_ext
  intro t
  exact (ConcreteCategory.congr_hom (map_ι (f j)) _).trans
    ((congrArg red (pointRead _ (fun t ↦ inverseSq t j) t)).trans
      ((inverseBase t j).trans (pointRead _ baseSq t).symm))

private abbrev equivAt (J : Type) (a : Bool ⟶ D B) :=
  diskWidePullbackFiberEquiv (compatible J) (carrierLimit J) a

private theorem readForward (t j : Bool) :
    ι F ((equivAt Bool basePoint source j).val t) = forwardValue t j := by
  have he : (comparison Bool).hom ≫ WidePullback.π (arrows Bool) j ≫ ι F =
      ι (P Bool) ≫ p j :=
    (diskWidePullbackIso_hom_π_assoc (compatible Bool) (carrierLimit Bool) j (ι F)).trans
      (map_ι (p j))
  exact (ConcreteCategory.congr_hom he (source.val t)).trans
    (congrArg (p j) (pointRead carrierPoint carrierSq t))

private theorem forwardAfter (t j : Bool) :
    ι F ((equivAt Bool (flip ≫ basePoint) (diskBaseFiberPrecomp (b Bool) flip basePoint source)
      j).val t) = forwardValue (!t) j := readForward (!t) j

private theorem forwardBefore (t j : Bool) :
    ι F ((diskBaseFiberPrecomp (f j) flip basePoint (equivAt Bool basePoint source j)).val t) =
      forwardValue (!t) j := readForward (!t) j

private theorem readInverse {J : Type} (a : Bool ⟶ D B)
    (x : ∀ j : J, {y : Bool ⟶ D F // y ≫ map (f j) = a}) (t : Bool) (j : J) :
    p j (ι (P J) ((equivAt J a).symm x |>.val t)) = ι F ((x j).val t) := by
  let m := WidePullback.lift (arrows := arrows J) a (fun j ↦ (x j).val)
    (fun j ↦ (x j).property)
  have hm : (m ≫ (comparison J).inv) ≫ ι (P J) ≫ p j = (x j).val ≫ ι F := by
    rw [Category.assoc, diskWidePullbackIso_inv_π, WidePullback.lift_π_assoc]
  exact ConcreteCategory.congr_hom hm t

private theorem readInverseBase {J : Type} (a : Bool ⟶ D B)
    (x : ∀ j : J, {y : Bool ⟶ D F // y ≫ map (f j) = a}) (t : Bool) :
    b J (ι (P J) ((equivAt J a).symm x |>.val t)) = ι B (a t) := by
  let m := WidePullback.lift (arrows := arrows J) a (fun j ↦ (x j).val)
    (fun j ↦ (x j).property)
  have hm : (m ≫ (comparison J).inv) ≫ ι (P J) ≫ b J = a ≫ ι B := by
    rw [Category.assoc, diskWidePullbackIso_inv_base, WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom hm t

private abbrev restrictedFamily (j : Bool) := diskBaseFiberPrecomp (f j) flip basePoint (family j)
private abbrev inverseAfter := ((equivAt Bool (flip ≫ basePoint)).symm restrictedFamily).val
private abbrev inverseBefore := (diskBaseFiberPrecomp (b Bool) flip basePoint
    ((equivAt Bool basePoint).symm family)).val

private theorem afterFactor (t j : Bool) :
    p j (ι (P Bool) (inverseAfter t)) = inverseValue (!t) j :=
  (readInverse (flip ≫ basePoint) restrictedFamily t j).trans
    (pointRead _ (fun t ↦ inverseSq t j) (!t))
private theorem beforeFactor (t j : Bool) :
    p j (ι (P Bool) (inverseBefore t)) = inverseValue (!t) j :=
  (readInverse basePoint family (!t) j).trans (pointRead _ (fun t ↦ inverseSq t j) (!t))

example : ι B ((flip ≫ basePoint) false) = 2 ∧ ι B ((flip ≫ basePoint) true) = 0 :=
  ⟨pointRead _ baseSq true, pointRead _ baseSq false⟩

example :
    (ι F ((equivAt Bool (flip ≫ basePoint)
        (diskBaseFiberPrecomp (b Bool) flip basePoint source) false).val false),
      ι F ((equivAt Bool (flip ≫ basePoint)
        (diskBaseFiberPrecomp (b Bool) flip basePoint source) true).val false)) = (6, 30) :=
  Prod.ext (forwardAfter false false) (forwardAfter false true)

example :
    (ι F ((diskBaseFiberPrecomp (f false) flip basePoint
        (equivAt Bool basePoint source false)).val false),
      ι F ((diskBaseFiberPrecomp (f true) flip basePoint
        (equivAt Bool basePoint source true)).val false)) = (6, 30) :=
  Prod.ext (forwardBefore false false) (forwardBefore false true)

example :
    (b Bool (ι (P Bool) (inverseAfter false)), p false (ι (P Bool) (inverseAfter false)),
       p true (ι (P Bool) (inverseAfter false))) = (2, 30, 18) :=
  Prod.ext ((readInverseBase (flip ≫ basePoint) restrictedFamily false).trans
    (pointRead _ baseSq true)) (Prod.ext (afterFactor false false) (afterFactor false true))

example :
    (b Bool (ι (P Bool) (inverseBefore false)), p false (ι (P Bool) (inverseBefore false)),
       p true (ι (P Bool) (inverseBefore false))) = (2, 30, 18) :=
  Prod.ext ((readInverseBase basePoint family true).trans (pointRead _ baseSq true))
    (Prod.ext (beforeFactor false false) (beforeFactor false true))

private def emptyFamily (a : Bool ⟶ D B) (j : Empty) :
    {y : Bool ⟶ D F // y ≫ map (f j) = a} := j.elim
private abbrev emptyAfter := ((equivAt Empty (flip ≫ basePoint)).symm
  (fun j ↦ diskBaseFiberPrecomp (f j) flip basePoint (emptyFamily basePoint j))).val
private abbrev emptyBefore := (diskBaseFiberPrecomp (b Empty) flip basePoint
  ((equivAt Empty basePoint).symm (emptyFamily basePoint))).val

example : (b Empty (ι (P Empty) (emptyAfter false)),
    b Empty (ι (P Empty) (emptyAfter true))) = (2, 0) :=
  Prod.ext ((readInverseBase (flip ≫ basePoint) _ false).trans (pointRead _ baseSq true))
    ((readInverseBase (flip ≫ basePoint) _ true).trans (pointRead _ baseSq false))

example : (b Empty (ι (P Empty) (emptyBefore false)),
    b Empty (ι (P Empty) (emptyBefore true))) = (2, 0) :=
  Prod.ext
    ((readInverseBase basePoint (emptyFamily basePoint) true).trans (pointRead _ baseSq true))
    ((readInverseBase basePoint (emptyFamily basePoint) false).trans (pointRead _ baseSq false))

end SquareZeroWideFiberStageNaturalityTest
