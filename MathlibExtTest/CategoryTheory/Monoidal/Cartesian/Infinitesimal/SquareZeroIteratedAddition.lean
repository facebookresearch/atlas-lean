/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIteratedAddition
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.RingTheory.DualNumber

/-!
# One-sided admission and a common-domain sum

In two successive dual-number extensions of `ℤ`, the triple `(ε,-ε,η)` has
a left iterated sum but no right one. The triple `(ε,2ε,3ε)` admits both
bracketings, and each produces `6ε`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (toUnit lift_fst_assoc lift_snd_assoc)
open scoped AddMonObj CommRingObj RingObj DualNumber

namespace SquareZeroIteratedAdditionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := DualNumber ℤ
private abbrev R := DualNumber A
private abbrev D := firstOrderInfinitesimals R
private abbrev T := 𝟙_ Type

private def epsilon (n : ℤ) : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr n : A)
private def eta : R := TrivSqZeroExt.inr 1

private theorem epsilon_sq (n : ℤ) : epsilon n * epsilon n = 0 := by
  rw [epsilon, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero]

private def point (a : R) (h : a * a = 0) : T ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ (fun _ ↦ h))

private theorem point_coord (a : R) (h : a * a = 0) : point a h ≫ ι R = ↾fun _ ↦ a :=
  lift_ι _ _

private abbrev e (n : ℤ) := point (epsilon n) (epsilon_sq n)
private abbrev f := point eta (TrivSqZeroExt.inr_mul_inr A _ _)

private theorem f_coord : f ≫ ι R = ↾fun _ ↦ eta :=
  point_coord eta (TrivSqZeroExt.inr_mul_inr A _ _)

private theorem rawDouble (a b : T ⟶ D) :
    CartesianMonoidalCategory.lift a b ≫ doubledProductCoord R =
      (a ≫ ι R) * (b ≫ ι R) + (a ≫ ι R) * (b ≫ ι R) := by
  simp only [doubledProductCoord, AddMonObj.comp_add, multiply_ι, MonObj.comp_mul,
    lift_fst_assoc, lift_snd_assoc]

private def admittedPair (a b : T ⟶ D) (h : CartesianMonoidalCategory.lift a b ≫
    doubledProductCoord R = 0) : AdditionDomainLift R a b :=
  ⟨pullback.lift (CartesianMonoidalCategory.lift a b) (toUnit T) (by
    rw [h, AddMonObj.comp_zero]), pullback.lift_fst _ _ _⟩

private theorem readNative {a b : T ⟶ D} (p : AdditionDomainLift R a b) :
    p.val ≫ additionDomainAdd R ≫ ι R = (a ≫ ι R) + (b ≫ ι R) := by
  rw [additionDomainAdd_ι, ← Category.assoc, p.property]
  simp only [carrierSum, AddMonObj.comp_add, lift_fst_assoc, lift_snd_assoc]

private def firstOpposite : AdditionDomainLift R (e 1) (e (-1)) :=
  admittedPair _ _ (by rw [rawDouble, point_coord, point_coord]; rfl)

private def leftOnly : LeftAdditionLift R (e 1) (e (-1)) f :=
  ⟨firstOpposite, admittedPair _ _ (by
    rw [rawDouble, Category.assoc, readNative, point_coord, point_coord, f_coord]
    rfl)⟩

example : Nonempty (LeftAdditionLift R (e 1) (e (-1)) f) := ⟨leftOnly⟩

example : ∃ q : T ⟶ leftAdditionDomain R, q ≫ leftAdditionTriple R =
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (e 1) (e (-1))) f :=
  (exists_leftAdditionTriple_iff R (e 1) (e (-1)) f).2 ⟨leftOnly⟩

example : ((leftOnly.2.val ≫ additionDomainAdd R ≫ ι R) PUnit.unit).snd.fst = 1 := by
  rw [readNative, Category.assoc, readNative, point_coord, point_coord, f_coord]
  rfl

private theorem rightExcluded : ¬ Nonempty (RightAdditionLift R (e 1) (e (-1)) f) := by
  rintro ⟨p⟩
  have hz : CartesianMonoidalCategory.lift (e (-1)) f ≫ doubledProductCoord R = 0 := by
    rw [← p.1.property, Category.assoc]
    simp only [additionDomainPair, pullback.condition, AddMonObj.comp_zero]
  rw [rawDouble, point_coord, f_coord] at hz
  have h := congrArg (fun g : T ⟶ R ↦ (g PUnit.unit).snd.snd) hz
  change (-2 : ℤ) = 0 at h
  exact (by decide : (-2 : ℤ) ≠ 0) h

example : ¬ ∃ q : T ⟶ rightAdditionDomain R, q ≫ rightAdditionTriple R =
    CartesianMonoidalCategory.lift (e 1) (CartesianMonoidalCategory.lift (e (-1)) f) :=
  fun h ↦ rightExcluded ((exists_rightAdditionTriple_iff R (e 1) (e (-1)) f).1 h)

private def sameDirection (m n : ℤ) : AdditionDomainLift R (e m) (e n) :=
  admittedPair _ _ (by
    rw [rawDouble, point_coord, point_coord]
    apply ConcreteCategory.hom_ext
    intro s
    change epsilon m * epsilon n + epsilon m * epsilon n = 0
    rw [epsilon, epsilon, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr,
      TrivSqZeroExt.inl_zero, zero_add])

private def commonLeft : LeftAdditionLift R (e 1) (e 2) (e 3) :=
  ⟨sameDirection 1 2, admittedPair _ _ (by
    rw [rawDouble, Category.assoc, readNative, point_coord, point_coord, point_coord]
    rfl)⟩

private def commonRight : RightAdditionLift R (e 1) (e 2) (e 3) :=
  ⟨sameDirection 2 3, admittedPair _ _ (by
    rw [rawDouble, Category.assoc, readNative, point_coord, point_coord, point_coord]
    rfl)⟩

example : (commonLeft.2.val ≫ additionDomainAdd R ≫ ι R) PUnit.unit = epsilon 6 := by
  rw [readNative, Category.assoc, readNative, point_coord, point_coord, point_coord]
  rfl

example : (commonRight.2.val ≫ additionDomainAdd R ≫ ι R) PUnit.unit = epsilon 6 := by
  rw [readNative, Category.assoc, readNative, point_coord, point_coord, point_coord]
  rfl

example : (epsilon 6).fst.snd = (6 : ℤ) := rfl

section OuterPullbacks

open _root_.CategoryTheory.CartesianMonoidalCategory
  (snd lift_whiskerRight lift_whiskerLeft whiskerLeft_snd)

local notation "P" => additionDomain R
local notation "inputPair" => additionDomainPair R
local notation "diskAdd" => additionDomainAdd R
local notation "pair" => CartesianMonoidalCategory.lift

private def oppositeOuter : T ⟶ leftAdditionDomain R :=
  pullback.lift (pair leftOnly.1.val f) leftOnly.2.val (by
    rw [lift_whiskerRight, leftOnly.2.property])

example : oppositeOuter ≫ leftAdditionTriple R = pair (pair (e 1) (e (-1))) f := by
  unfold oppositeOuter leftAdditionTriple
  rw [pullback.lift_fst_assoc, lift_whiskerRight, leftOnly.1.property]

example :
    (oppositeOuter ≫ pullback.snd (diskAdd ▷ D) inputPair ≫ diskAdd ≫ ι R) PUnit.unit = eta := by
  unfold oppositeOuter
  rw [pullback.lift_snd_assoc, readNative, Category.assoc, readNative,
    point_coord, point_coord, f_coord]
  rfl

example : ¬ ∃ q : T ⟶ rightAdditionDomain R, q ≫ rightAdditionTriple R =
    pair (e 1) (pair (e (-1)) f) := by
  rintro ⟨q, hq⟩
  let binary : T ⟶ P := q ≫ pullback.fst (D ◁ diskAdd) inputPair ≫ snd D P
  have hbinary : binary ≫ inputPair = pair (e (-1)) f := by
    have h := congrArg (· ≫ snd D (D ⊗ D)) hq
    simpa only [binary, rightAdditionTriple, Category.assoc, whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd] using h
  have hzero : pair (e (-1)) f ≫ doubledProductCoord R = 0 := by
    rw [← hbinary, Category.assoc]
    simp only [additionDomainPair, pullback.condition, AddMonObj.comp_zero]
  rw [rawDouble, point_coord, f_coord] at hzero
  have h := congrArg (fun g : T ⟶ R ↦ (g PUnit.unit).snd.snd) hzero
  change (-2 : ℤ) = 0 at h
  exact (by decide : (-2 : ℤ) ≠ 0) h

private def commonOuterLeft : T ⟶ leftAdditionDomain R :=
  pullback.lift (pair commonLeft.1.val (e 3)) commonLeft.2.val (by
    rw [lift_whiskerRight, commonLeft.2.property])

private def commonOuterRight : T ⟶ rightAdditionDomain R :=
  pullback.lift (pair (e 1) commonRight.1.val) commonRight.2.val (by
    rw [lift_whiskerLeft, commonRight.2.property])

example : commonOuterLeft ≫ leftAdditionTriple R = pair (pair (e 1) (e 2)) (e 3) := by
  unfold commonOuterLeft leftAdditionTriple
  rw [pullback.lift_fst_assoc, lift_whiskerRight, commonLeft.1.property]

example : commonOuterRight ≫ rightAdditionTriple R = pair (e 1) (pair (e 2) (e 3)) := by
  unfold commonOuterRight rightAdditionTriple
  rw [pullback.lift_fst_assoc, lift_whiskerLeft, commonRight.1.property]

example : (commonOuterLeft ≫ pullback.snd (diskAdd ▷ D) inputPair ≫ diskAdd ≫ ι R)
    PUnit.unit = epsilon 6 := by
  unfold commonOuterLeft
  rw [pullback.lift_snd_assoc, readNative, Category.assoc, readNative,
    point_coord, point_coord, point_coord]
  rfl

example : (commonOuterRight ≫ pullback.snd (D ◁ diskAdd) inputPair ≫ diskAdd ≫ ι R)
    PUnit.unit = epsilon 6 := by
  unfold commonOuterRight
  rw [pullback.lift_snd_assoc, readNative, Category.assoc, readNative,
    point_coord, point_coord, point_coord]
  rfl

end OuterPullbacks

end SquareZeroIteratedAdditionTest
