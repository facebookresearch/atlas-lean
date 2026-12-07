/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTAnchors
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRT
import Mathlib.Tactic.FinCases

/-!
With no selected edges, the moduli `8` and `6` have disconnected support at `2`,
but every order-two tuple reduces to zero modulo their gcd. Replacing `6` by `12`
leaves the native tuples `(2,2)` and `(0,0)` distinguishable modulo the gcd `4`.
-/

noncomputable section

open CategoryTheory Limits higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSparseCRTAnchorsTests

open HigherTupleSparseCRTTests (point point_read)
attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev J := Fin 2
private abbrev noEdges (_ _ : J) : Prop := False
private def positive : J → ℕ := ![8, 6]
private def negative : J → ℕ := ![8, 12]
private abbrev D (m : ℕ) := higherInfinitesimalsTuple (ZMod m) 2 2
private abbrev g (M : J → ℕ) (i j : J) := Nat.gcd (M i) (M j)
private abbrev lhs (M : J → ℕ) (i j : J) :
    CommRingObjCat.mk (ZMod (M i)) ⟶ CommRingObjCat.mk (ZMod (g M i j)) :=
  CommRingObjCat.Hom.mk (↾(ZMod.castHom (Nat.gcd_dvd_left _ _) _))
private abbrev rhs (M : J → ℕ) (i j : J) :
    CommRingObjCat.mk (ZMod (M j)) ⟶ CommRingObjCat.mk (ZMod (g M i j)) :=
  CommRingObjCat.Hom.mk (↾(ZMod.castHom (Nat.gcd_dvd_right _ _) _))

example : ¬ CRTPrimePowerConnected positive noEdges := by
  intro connected
  have path := connected 2 1 Nat.prime_two (by decide) 0 1 (by decide) (by decide)
  have stay : ∀ j, Relation.ReflTransGen
      (fun i j ↦ (noEdges i j ∨ noEdges j i) ∧ 2 ^ 1 ∣ positive i ∧ 2 ^ 1 ∣ positive j) 0 j →
        j = 0 := by
    intro j h
    cases h with
    | refl => rfl
    | tail _ h => exact (h.1.elim id id).elim
  exact (by decide : (1 : J) ≠ 0) (stay 1 path)

private theorem modTwo_zero (x : PUnit ⟶ D 2) (c : Fin 2) :
    (x ≫ coord (ZMod 2) 2 2 c) PUnit.unit = 0 := by
  have h := prod_coord (ZMod 2) 2 2 x (fun _ ↦ c)
  rw [Fin.prod_univ_three] at h
  let a := (x ≫ coord (ZMod 2) 2 2 c) PUnit.unit
  have nil : a * a * a = 0 := ConcreteCategory.congr_hom h PUnit.unit
  exact (by decide : ∀ b : ZMod 2, b * b * b = 0 → b = 0) a nil

private theorem positiveExtends (x : FiniteCRTSparseTupleFamily positive noEdges 2 2 PUnit) :
    ∃ y : FiniteCRTTupleFamily positive 2 2 PUnit, y.val = x.val := by
  refine ⟨⟨x.val, ?_⟩, rfl⟩
  intro i j
  change x.val i ≫ map 2 2 (lhs positive i j) = x.val j ≫ map 2 2 (rhs positive i j)
  have same (l r : PUnit ⟶ D 2) : l = r := by
    apply hom_ext (ZMod 2) 2 2
    intro c
    apply ConcreteCategory.ext_apply
    rintro ⟨⟩
    exact (modTwo_zero l c).trans (modTwo_zero r c).symm
  have diagonal (i : J) : lhs positive i i = rhs positive i i := rfl
  fin_cases i <;> fin_cases j
  · rw [diagonal]
  · exact same _ _
  · exact same _ _
  · rw [diagonal]

private def positiveValues (i : J) (c : Fin 2) : ZMod (positive i) :=
  if i = 0 then (if c = 0 then 2 else 6) else 0
private theorem positiveWords : ∀ i a b c,
    positiveValues i a * positiveValues i b * positiveValues i c = 0 := by decide

example :
    ((point (positiveValues 0) (positiveWords 0) ≫ map 2 2 (lhs positive 0 1)) ≫
      coord (ZMod (g positive 0 1)) 2 2 0) PUnit.unit = 0 ∧
    ((point (positiveValues 1) (positiveWords 1) ≫ map 2 2 (rhs positive 0 1)) ≫
      coord (ZMod (g positive 0 1)) 2 2 0) PUnit.unit = 0 ∧
    (point (positiveValues 0) (positiveWords 0) ≫ coord (ZMod (positive 0)) 2 2 0) PUnit.unit = 2 :=
  ⟨modTwo_zero _ _, modTwo_zero _ _, (point_read _ _ _).trans (by decide)⟩

private def negativeValues (i : J) (_ : Fin 2) : ZMod (negative i) := if i = 0 then 2 else 0
private theorem negativeWords : ∀ i a b c,
    negativeValues i a * negativeValues i b * negativeValues i c = 0 := by decide
private abbrev bad : FiniteCRTSparseTupleFamily negative noEdges 2 2 PUnit :=
  ⟨fun i ↦ point (negativeValues i) (negativeWords i), fun _ _ h ↦ h.elim⟩

private theorem badRead :
    ((bad.val 0 ≫ map 2 2 (lhs negative 0 1)) ≫
      coord (ZMod (g negative 0 1)) 2 2 0) PUnit.unit = 2 ∧
    ((bad.val 1 ≫ map 2 2 (rhs negative 0 1)) ≫
      coord (ZMod (g negative 0 1)) 2 2 0) PUnit.unit = 0 := by
  rw [Category.assoc, Category.assoc, map_coord 2 2 (lhs negative 0 1),
    map_coord 2 2 (rhs negative 0 1), ← Category.assoc, ← Category.assoc]
  change (lhs negative 0 1).hom ((bad.val 0 ≫ coord (ZMod 8) 2 2 0) PUnit.unit) = 2 ∧
    (rhs negative 0 1).hom ((bad.val 1 ≫ coord (ZMod 12) 2 2 0) PUnit.unit) = 0
  rw [show (bad.val 0 ≫ coord (ZMod 8) 2 2 0) PUnit.unit = 2 from
      point_read (negativeValues 0) (negativeWords 0) 0,
    show (bad.val 1 ≫ coord (ZMod 12) 2 2 0) PUnit.unit = 0 from
      point_read (negativeValues 1) (negativeWords 1) 0]
  decide

example : ¬ ∃ y : FiniteCRTTupleFamily negative 2 2 PUnit, y.val = bad.val := by
  rintro ⟨y, hy⟩
  have h := y.property 0 1
  change y.val 0 ≫ map 2 2 (lhs negative 0 1) = y.val 1 ≫ map 2 2 (rhs negative 0 1) at h
  rw [hy] at h
  have eq := congrArg (fun f : PUnit ⟶ D (g negative 0 1) ↦
    (f ≫ coord (ZMod (g negative 0 1)) 2 2 0) PUnit.unit) h
  exact (by decide : (2 : ZMod (g negative 0 1)) ≠ 0) (badRead.1.symm.trans (eq.trans badRead.2))

private def evaluate (M : J → ℕ) (i : J) : (PUnit ⟶ ZMod (M i)) →+* ZMod (M i) where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

example : ∃ i : J, (positive i).factorization 2 > 0 := by
  have h := (finiteCRTSparseTuple_extends_iff_anchored_support positive noEdges 2 2
    (by decide) (evaluate positive) (fun _ _ ↦ rfl) 0).mp positiveExtends
  have sep : ¬ Relation.ReflTransGen
      (fun i j ↦ (noEdges i j ∨ noEdges j i) ∧ 2 ^ 1 ∣ positive i ∧ 2 ^ 1 ∣ positive j) 0 1 := by
    intro path
    cases path with
    | tail _ last => exact (last.1.elim id id).elim
  obtain ⟨i, _, hi⟩ := h 2 0 Nat.prime_two 0 1 (by decide) (by decide) sep
  exact ⟨i, hi⟩

end HigherTupleSparseCRTAnchorsTests
