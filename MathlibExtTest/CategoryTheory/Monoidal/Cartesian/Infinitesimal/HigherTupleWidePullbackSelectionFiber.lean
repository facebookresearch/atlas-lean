/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectionFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Repeating a selected factor fixes that factor but does not fix the omitted factor.
The latter has two choices with different nonzero mixed products. The empty
selector retains the same nonzero base.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackSelectionFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B := ZMod 16
private abbrev R := ZMod 512
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev reduction : R →+* B := ZMod.castHom (by decide : 16 ∣ 512) B

private def ringMap : CommRingObjCat.mk R ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ reduction x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ reduction.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ reduction.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ reduction.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ reduction.map_mul ab.1 ab.2) }

private abbrev f (_ : Bool) := ringMap
private abbrev selector {J : Type} (_ : J) := false
private abbrev arrow {J : Type} (_ : J) := map 2 2 ringMap
private abbrev diagram (J : Type) :=
  WidePullbackShape.wideCospan (D B) (fun _ : J ↦ D R) arrow
private abbrev cone (J : Type) : WidePullbackCone (arrow (J := J)) := limit.cone (diagram J)
private abbrev limiting (J : Type) : IsLimit (cone J) := limit.isLimit _
private abbrev source := cone Bool
private abbrev select (J : Type) :=
  widePullbackTupleFactorMap f (selector (J := J)) 2 2 source (cone J) (limiting J)

private def point {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k, a i * a j * a k = 0) : T ⟶ D S :=
  lift S 2 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ha (word 0) (word 1) (word 2)))

private theorem pointCoord {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    (point a ha ≫ coord S 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ j) PUnit.unit

private def baseValues : Fin 2 → B := ![8, 0]
private def values : Fin 3 → Fin 2 → R := ![![8, 16], ![24, 16], ![8, 32]]
private theorem baseCubic : ∀ i j k, baseValues i * baseValues j * baseValues k = 0 := by decide
private theorem cubic : ∀ a i j k, values a i * values a j * values a k = 0 := by decide
private theorem reduces : ∀ a i, reduction (values a i) = baseValues i := by decide
private abbrev basePoint := point baseValues baseCubic
private abbrev factorPoint (a : Fin 3) := point (values a) (cubic a)

private theorem overBase (a : Fin 3) : factorPoint a ≫ map 2 2 ringMap = basePoint := by
  apply hom_ext B 2 2
  intro j
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Category.assoc, map_coord 2 2 ringMap, ← Category.assoc]
  change reduction ((factorPoint a ≫ coord R 2 2 j) PUnit.unit) = _
  rw [pointCoord, pointCoord]
  exact reduces a j

private def target {J : Type} (values : J → Fin 3) : T ⟶ (cone J).pt :=
  WidePullbackCone.IsLimit.lift (limiting J) basePoint
    (fun j ↦ factorPoint (values j)) (fun j ↦ overBase (values j))

private theorem target_base {J : Type} (values : J → Fin 3) :
    target values ≫ (cone J).base = basePoint :=
  WidePullbackCone.IsLimit.lift_base (limiting J) _ _ _
private theorem target_factor {J : Type} (values : J → Fin 3) (j : J) :
    target values ≫ (cone J).π j = factorPoint (values j) :=
  WidePullbackCone.IsLimit.lift_π (limiting J) _ _ _ _

private abbrev good (J : Type) := target (fun _ : J ↦ (0 : Fin 3))
private abbrev cmp (J : Type) := wideTupleSelectionFiberEquiv f (selector (J := J)) 2 2
  (cone J) (good J) source (limiting Bool) (limiting J)
private abbrev omitted (J : Type) : { i : Bool // ∀ j : J, selector j ≠ i } :=
  ⟨true, fun _ ↦ Bool.false_ne_true⟩

private def sourceValues (a : Fin 3) (i : Bool) : Fin 3 := if i then a else 0
private def input (a : Fin 3) : T ⟶ source.pt := target (sourceValues a)

private def fiberPoint (a : Fin 3) : { z : T ⟶ source.pt // z ≫ select Bool = good Bool } := by
  refine ⟨input a, ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext (limiting Bool)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, input,
      target_base, target_base]
  · intro j
    rw [Category.assoc, widePullbackTupleFactorMap_π, input, target_factor, target_factor]
    rfl

private def choices (a : Fin 3) : WideTupleSelectionFiberData f (selector (J := Bool)) 2 2
    (cone Bool) (good Bool) where
  omitted _ := ⟨factorPoint a, (overBase a).trans (target_base _).symm⟩
  repeated j j' _ := by
    simp only [cast_eq]
    rw [target_factor (fun _ : Bool ↦ (0 : Fin 3)) j,
      target_factor (fun _ : Bool ↦ (0 : Fin 3)) j']

private def mixed (z : T ⟶ D R) : R :=
  (z ≫ coord R 2 2 0) PUnit.unit * (z ≫ coord R 2 2 1) PUnit.unit

private theorem readForward (a : Fin 3) :
    ((cmp Bool (fiberPoint a)).omitted (omitted Bool)).val = factorPoint a := by
  change input a ≫ source.π true = _
  rw [input, target_factor]
  rfl

private theorem readInverse (a : Fin 3) :
    ((cmp Bool).symm (choices a)).val ≫ source.π true = factorPoint a := by
  change (assembleFiber f selector 2 2 (cone Bool) (good Bool) source (limiting Bool)
    (limiting Bool) (choices a)).val ≫ source.π true = _
  rw [assembleFiber, WidePullbackCone.IsLimit.lift_π]
  unfold assembleLeg
  rw [dite_eq_right (show ¬ ∃ j : Bool, selector j = true from
    fun ⟨j, hj⟩ ↦ Bool.false_ne_true hj)]
  rfl

example : mixed (((cmp Bool (fiberPoint 1)).omitted (omitted Bool)).val) = 384 ∧
    mixed (((cmp Bool (fiberPoint 2)).omitted (omitted Bool)).val) = 256 := by
  rw [readForward 1, readForward 2]
  simp only [mixed, pointCoord]
  decide

example : mixed (((cmp Bool).symm (choices 1)).val ≫ source.π true) = 384 ∧
    mixed (((cmp Bool).symm (choices 2)).val ≫ source.π true) = 256 := by
  rw [readInverse 1, readInverse 2]
  simp only [mixed, pointCoord]
  decide

private def mismatch (j : Bool) : Fin 3 := if j then 1 else 0

example : IsEmpty { z : T ⟶ source.pt // z ≫ select Bool = target mismatch } := by
  refine ⟨fun z ↦ ?_⟩
  have h (j : Bool) : target mismatch ≫ (cone Bool).π j = z.val ≫ source.π false := by
    have hπ := congrArg (fun p : T ⟶ (cone Bool).pt ↦ p ≫ (cone Bool).π j) z.property
    rw [Category.assoc, widePullbackTupleFactorMap_π] at hπ
    exact hπ.symm
  have he := (h false).trans (h true).symm
  rw [target_factor mismatch false, target_factor mismatch true] at he
  have hcoord := congrArg (fun p : T ⟶ D R ↦ (p ≫ coord R 2 2 0) PUnit.unit) he
  rw [pointCoord, pointCoord] at hcoord
  exact (by decide : values 0 0 ≠ values 1 0) hcoord

private def emptyChoices : WideTupleSelectionFiberData f (selector (J := Fin 0)) 2 2
    (cone (Fin 0)) (good (Fin 0)) where
  omitted i := ⟨factorPoint (sourceValues 2 i.val), (overBase _).trans (target_base _).symm⟩
  repeated j := isEmptyElim j

example : (((cmp (Fin 0)).symm emptyChoices).val ≫ source.base ≫ coord B 2 2 0) PUnit.unit = 8 := by
  have hb : ((cmp (Fin 0)).symm emptyChoices).val ≫ source.base =
      good (Fin 0) ≫ (cone (Fin 0)).base := by
    change (assembleFiber f selector 2 2 (cone (Fin 0)) (good (Fin 0)) source (limiting Bool)
      (limiting (Fin 0)) emptyChoices).val ≫ source.base = _
    exact WidePullbackCone.IsLimit.lift_base (limiting Bool) _ _ _
  rw [← Category.assoc, hb, target_base, pointCoord]
  decide

end HigherTupleWidePullbackSelectionFiberTests
