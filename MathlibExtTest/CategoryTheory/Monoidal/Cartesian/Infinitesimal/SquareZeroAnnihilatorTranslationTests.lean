/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAnnihilatorTranslation
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.RingTheory.DualNumber

/-! A two-stage family in the iterated integer dual numbers has a nontrivial translation. -/

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj CommRingObj RingObj DualNumber

noncomputable section

namespace SquareZeroAnnihilatorTranslationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Inner := DualNumber ℤ
private abbrev R := DualNumber Inner
private abbrev D := firstOrderInfinitesimals R

private def outer (n : ℤ) : R := TrivSqZeroExt.inr (n : Inner)

private def outerPoint (n : Bool → ℤ) : Bool ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun b ↦ outer (n b))
    (ConcreteCategory.hom_ext _ _ fun _ ↦ TrivSqZeroExt.inr_mul_inr _ _ _)

private theorem outerPoint_coord (n : Bool → ℤ) (b : Bool) :
    (outerPoint n ≫ ι R) b = outer (n b) :=
  congrArg (fun f : Bool ⟶ R ↦ f b) (firstOrderInfinitesimals.lift_ι _ _)

private abbrev dn (b : Bool) : ℤ := if b then 2 else 1
private abbrev xn (b : Bool) : ℤ := if b then 7 else 3
private def d : Bool ⟶ D := outerPoint dn
private def x : Bool ⟶ D := outerPoint xn

private def xFibre : annihilatorFibre R d :=
  ⟨x, (annihilatorFibre_condition R x d).2 (by
    apply ConcreteCategory.hom_ext
    intro b
    change (x ≫ ι R) b * (d ≫ ι R) b = 0
    rw [show (x ≫ ι R) b = outer (xn b) from outerPoint_coord xn b,
      show (d ≫ ι R) b = outer (dn b) from outerPoint_coord dn b]
    exact TrivSqZeroExt.inr_mul_inr _ _ _)⟩

-- Compute from the actual equalizer factorizations, without the translation readback lemmas.
private theorem direct_forward {m : Bool ⟶ D} (p : annihilatorFibre R m) :
    (annihilatorTranslate R m p).val ≫ ι R = p.val ≫ ι R + m ≫ ι R := by
  simp only [annihilatorTranslate, firstOrderInfinitesimals.shift,
    Equiv.coe_fn_mk, firstOrderInfinitesimals.lift_ι]

private theorem direct_inverse {m : Bool ⟶ D} (p : annihilatorFibre R m) :
    ((annihilatorTranslate R m).symm p).val ≫ ι R = p.val ≫ ι R + -(m ≫ ι R) := by
  simp only [annihilatorTranslate, firstOrderInfinitesimals.shift,
    Equiv.coe_fn_mk, Equiv.symm_mk, firstOrderInfinitesimals.lift_ι]

private def readAt (b : Bool) (z : Bool ⟶ R) : ℤ := ((z b).snd).fst

example : readAt false ((annihilatorTranslate R d xFibre).val ≫ ι R) = 4 ∧
    readAt true ((annihilatorTranslate R d xFibre).val ≫ ι R) = 9 := by
  rw [direct_forward]
  constructor
  · change (((x ≫ ι R) false + (d ≫ ι R) false).snd).fst = 4
    rw [show (x ≫ ι R) false = outer (xn false) from outerPoint_coord xn false,
      show (d ≫ ι R) false = outer (dn false) from outerPoint_coord dn false]
    rfl
  · change (((x ≫ ι R) true + (d ≫ ι R) true).snd).fst = 9
    rw [show (x ≫ ι R) true = outer (xn true) from outerPoint_coord xn true,
      show (d ≫ ι R) true = outer (dn true) from outerPoint_coord dn true]
    rfl

example : readAt false (((annihilatorTranslate R d).symm xFibre).val ≫ ι R) = 2 ∧
    readAt true (((annihilatorTranslate R d).symm xFibre).val ≫ ι R) = 5 := by
  rw [direct_inverse]
  constructor
  · change (((x ≫ ι R) false + -((d ≫ ι R) false)).snd).fst = 2
    rw [show (x ≫ ι R) false = outer (xn false) from outerPoint_coord xn false,
      show (d ≫ ι R) false = outer (dn false) from outerPoint_coord dn false]
    rfl
  · change (((x ≫ ι R) true + -((d ≫ ι R) true)).snd).fst = 5
    rw [show (x ≫ ι R) true = outer (xn true) from outerPoint_coord xn true,
      show (d ≫ ι R) true = outer (dn true) from outerPoint_coord dn true]
    rfl

private def flip : Bool ⟶ Bool := ↾Bool.not

-- Both paths use the genuine pullback of the parameter along Boolean negation.
example : readAt false ((restrictAnnihilator R flip (annihilatorTranslate R d xFibre)).val ≫
      ι R) = 9 ∧
    readAt false ((annihilatorTranslate R (flip ≫ d) (restrictAnnihilator R flip xFibre)).val ≫
      ι R) = 9 := by
  constructor
  · change readAt true ((annihilatorTranslate R d xFibre).val ≫ ι R) = 9
    rw [direct_forward]
    change (((x ≫ ι R) true + (d ≫ ι R) true).snd).fst = 9
    rw [show (x ≫ ι R) true = outer (xn true) from outerPoint_coord xn true,
      show (d ≫ ι R) true = outer (dn true) from outerPoint_coord dn true]
    rfl
  · rw [direct_forward]
    change (((x ≫ ι R) true + (d ≫ ι R) true).snd).fst = 9
    rw [show (x ≫ ι R) true = outer (xn true) from outerPoint_coord xn true,
      show (d ≫ ι R) true = outer (dn true) from outerPoint_coord dn true]
    rfl

private def inner : Inner := TrivSqZeroExt.inr 1
private def other : R := TrivSqZeroExt.inl inner
private theorem other_sq : other * other = 0 := by
  rw [other, TrivSqZeroExt.inl_mul_inl, inner, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero]

private def outside : Bool ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ other) (ConcreteCategory.hom_ext _ _ fun _ ↦ other_sq)

-- The other nilpotent direction is in the disk but not in this native fibre.
example : CartesianMonoidalCategory.lift outside d ≫ multiply R ≠
    CartesianMonoidalCategory.toUnit Bool ≫ zero R := by
  intro h
  have hcoord := congrArg (fun f : Bool ⟶ D ↦ f ≫ ι R) h
  have hproduct : (CartesianMonoidalCategory.lift outside d ≫ multiply R) ≫ ι R =
      (outside ≫ ι R) * (d ≫ ι R) := by
    rw [Category.assoc, multiply_ι, MonObj.comp_mul]
    simp
  rw [hproduct, toUnit_zero_ι] at hcoord
  have hm' := congrArg (fun f : Bool ⟶ R ↦ f false) hcoord
  change (outside ≫ ι R) false * (d ≫ ι R) false = 0 at hm'
  have ho : (outside ≫ ι R) false = other :=
    congrArg (fun f : Bool ⟶ R ↦ f false) (firstOrderInfinitesimals.lift_ι _ _)
  rw [ho, show (d ≫ ι R) false = outer 1 from outerPoint_coord dn false] at hm'
  have hmix := congrArg (fun y : R ↦ y.snd.snd) hm'
  change (1 : ℤ) = 0 at hmix
  exact one_ne_zero hmix

end SquareZeroAnnihilatorTranslationTest
