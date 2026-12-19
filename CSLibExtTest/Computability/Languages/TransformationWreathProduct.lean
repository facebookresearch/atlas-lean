/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.TransformationWreathProduct
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Nat.Defs

open Cslib.TransformationWreathProduct

private def natInclusion : ℕ →ₙ* ℕ where
  toFun n := n
  map_mul' _ _ := rfl

private def powers : EndomorphismAction ℕ ℕ where
  action :=
    { smul := fun n a ↦ a ^ n
      one_smul := pow_one
      mul_smul := fun m n a ↦ by
        change a ^ (m * n) = (a ^ n) ^ m
        rw [← pow_mul, Nat.mul_comm m n] }
  map_mul n a b := mul_pow a b n

-- The second factor is twisted by the first factor's exponent before multiplying.
example :
    let x : SemidirectProduct natInclusion powers := ⟨2, 3⟩
    let y : SemidirectProduct natInclusion powers := ⟨5, 7⟩
    let e := semidirectToWreath natInclusion powers
    (x * y).base = 250 ∧ (e (x * y)).top = 21 ∧
      (e (x * y)).base 2 = 62500 ∧ (e x * e y).base 2 = 62500 := by
  decide

private def natRegular : TransformationSemigroup ℕ ℕ :=
  rightRegular natInclusion (fun _ _ h ↦ h)

-- Starting at q=5, the second base function reads the shifted q=10, not 5.
example :
    let u : WreathProduct ℕ natRegular.action := ⟨fun q ↦ q + 1, 2⟩
    let v : WreathProduct ℕ natRegular.action := ⟨fun q ↦ q + 4, 3⟩
    (natRegular.wreath natRegular).act (2, 5) (u * v) = (168, 30) := by
  decide

private inductive Base where
  | a | b
  deriving DecidableEq

private instance : Semigroup Base where
  mul _ y := y
  mul_assoc _ _ _ := rfl

-- The two constant maps on Base, with ordinary function composition.
private inductive ConstMap where
  | toA | toB
  deriving DecidableEq

private def ConstMap.eval : ConstMap → Base → Base
  | .toA, _ => .a
  | .toB, _ => .b

private instance : Semigroup ConstMap where
  mul x _ := x
  mul_assoc _ _ _ := rfl

example (f g : ConstMap) (x : Base) : (f * g).eval x = f.eval (g.eval x) := by
  cases f <;> rfl

private def trivialBase : EndomorphismAction (WithOne ConstMap) Base where
  action :=
    { smul := fun _ a ↦ a
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  map_mul := fun _ _ _ ↦ rfl

-- Both factors are noncommutative and have no two-sided identity. With a trivial
-- left action, their opposite choices of which factor survives are visible directly.
example :
    let i := withOneInclusion ConstMap
    let x : SemidirectProduct i trivialBase := ⟨.a, .toA⟩
    let y : SemidirectProduct i trivialBase := ⟨.b, .toB⟩
    let e := semidirectToWreath i trivialBase
    let A := regularWreath Base ConstMap
    let z : WithOne Base × WithOne ConstMap := (1, 1)
    x * y = ⟨.b, .toA⟩ ∧ y * x = ⟨.a, .toB⟩ ∧
      A.act (A.act z (e x)) (e y) = A.act z (e x * e y) ∧
      A.act z (e x * e y) = ((Base.b : WithOne Base), (ConstMap.toA : WithOne ConstMap)) ∧
      A.act (A.act z (e y)) (e x) = A.act z (e y * e x) ∧
      A.act z (e y * e x) = ((Base.a : WithOne Base), (ConstMap.toB : WithOne ConstMap)) ∧
      (e x).base 1 = Base.a ∧ (e y).base 1 = Base.b ∧
      (e x).top = ConstMap.toA ∧ (e y).top = ConstMap.toB := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Extend `ConstMap.eval` along the inclusion: coerced maps keep their old action,
-- while the freshly adjoined identity fixes the base.
private def liftedEval (m : WithOne ConstMap) (x : Base) : Base := by
  cases m using WithOne.recOneCoe with
  | one => exact x
  | coe f => exact f.eval x

private def constantBase : EndomorphismAction (WithOne ConstMap) Base where
  action :=
    { smul := liftedEval
      one_smul := fun _ ↦ rfl
      mul_smul := by
        intro m n x
        change liftedEval (m * n) x = liftedEval m (liftedEval n x)
        cases m using WithOne.recOneCoe with
        | one => rw [one_mul] <;> rfl
        | coe f =>
          cases n using WithOne.recOneCoe with
          | one => rw [mul_one] <;> rfl
          | coe g => rw [← WithOne.coe_mul] <;> cases f <;> rfl }
  map_mul := fun _ _ _ ↦ rfl

private def actionX : SemidirectProduct (withOneInclusion ConstMap) constantBase := ⟨.b, .toA⟩
private def actionY : SemidirectProduct (withOneInclusion ConstMap) constantBase := ⟨.a, .toB⟩

-- The two products twist the base in opposite ways. Check the homomorphism in both
-- orders, and check the shifted lookup at a coerced constant distinct from the top.
example :
    let e := semidirectToWreath (withOneInclusion ConstMap) constantBase
    let a : WithOne ConstMap := ↑ConstMap.toA
    let b : WithOne ConstMap := ↑ConstMap.toB
    actionX * actionY = ⟨.a, .toA⟩ ∧ actionY * actionX = ⟨.b, .toB⟩ ∧
      e (actionX * actionY) = e actionX * e actionY ∧
      e (actionY * actionX) = e actionY * e actionX ∧
      ((e actionX * e actionY).base 1, (e actionX * e actionY).base b) = (Base.a, Base.b) ∧
      ((e actionY * e actionX).base 1, (e actionY * e actionX).base a) = (Base.b, Base.a) := by
  dsimp only
  exact ⟨rfl, rfl, map_mul _ _ _, map_mul _ _ _, rfl, rfl⟩

-- At the fresh unit the embedded base recovers x.base; the coerced toA instead
-- evaluates to `a`, so choosing the wrong recovery index is observable.
example :
    let e := semidirectToWreath (withOneInclusion ConstMap) constantBase
    (e actionX).base 1 = actionX.base ∧
      (e actionX).base (↑ConstMap.toA : WithOne ConstMap) = Base.a ∧
      (e actionX).base (↑ConstMap.toA : WithOne ConstMap) ≠ actionX.base := by
  exact ⟨rfl, rfl, by decide⟩

-- Evaluation at the adjoined identity recovers the base, and the top is unchanged.
example (ρ : EndomorphismAction (WithOne ℕ) ℕ) :
    Function.Injective (semidirectToWreath (withOneInclusion ℕ) ρ) :=
  semidirectToWreath_injective (withOneInclusion ℕ) ρ
