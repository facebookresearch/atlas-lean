/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.UnitalResourceAlgebra

/-!
# Resource-algebra tests

The three-element example needs no global unit: multiplying two small elements
already gives the middle element. The one-slot partial monoid models exclusive ownership.
-/

namespace Cslib.ResourceAlgebraTests

open ResourceAlgebra

private inductive Level where
  | low | mid | high

private def combine : Level → Level → Level
  | .high, _ | _, .high => .high
  | _, _ => .mid

private def core : Level → WithOne Level
  | .low => 1
  | .mid => ↑Level.mid
  | .high => ↑Level.high

private def levelValid (a : Level) : Prop := a ≠ .high

@[instance_reducible]
private def levelSemigroup : CommSemigroup Level where
  mul := combine
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl

local instance levelRA : ResourceAlgebra Level where
  toCommSemigroup := levelSemigroup
  Valid := levelValid
  pcore := core
  pcore_mul := by
    intro a c hc
    cases a with
    | low => exact (WithOne.coe_ne_one hc.symm).elim
    | mid => obtain rfl := WithOne.coe_injective hc; rfl
    | high => obtain rfl := WithOne.coe_injective hc; rfl
  pcore_idem := by
    intro a c hc
    cases a with
    | low => exact (WithOne.coe_ne_one hc.symm).elim
    | mid => obtain rfl := WithOne.coe_injective hc; rfl
    | high => obtain rfl := WithOne.coe_injective hc; rfl
  pcore_mono := by
    rintro a b c hc ⟨x, rfl⟩
    cases a with
    | low => exact (WithOne.coe_ne_one hc.symm).elim
    | mid =>
      obtain rfl := WithOne.coe_injective hc
      refine ⟨combine .mid x, ?_, x, rfl⟩
      cases x <;> rfl
    | high =>
      obtain rfl := WithOne.coe_injective hc
      exact ⟨.high, rfl, .high, rfl⟩
  valid_mul_left := by
    intro a b h ha
    subst a
    exact h rfl

private theorem level_mul (a b : Level) : a * b = combine a b :=
  @ResourceAlgebra.mul_mk Level levelSemigroup _ _ _ _ _ _ a b

-- The ordinary carrier supplies the extension witness, not the adjoined no-frame element.
example : ¬ Level.low ∣ Level.low := by
  intro h
  obtain ⟨x, hx⟩ := exists_eq_mul_right_of_dvd h
  rw [level_mul] at hx
  cases x <;> cases hx

example : Level.mid ∣ Level.high := Dvd.intro .high ((level_mul _ _).trans rfl)

example (e : Level) : ¬ levelRA.IsUnit e := by
  intro he
  have h : e * Level.low = Level.low := (ResourceAlgebra.isUnit_iff.mp he).2.1 .low
  rw [level_mul] at h
  cases e <;> cases h

-- These concrete expected values are computed in the test model, not through imported fields.
example : core Level.low = 1 := rfl

example : core Level.mid = ↑Level.mid := rfl

example : core Level.high = ↑Level.high := rfl

example : combine Level.mid Level.mid = Level.mid := rfl

example : combine (combine Level.low Level.mid) Level.high = Level.high := rfl

example : combine Level.high Level.mid = combine Level.mid Level.high := rfl

example : levelValid Level.mid := by intro h; cases h

example : ¬ levelValid (combine Level.mid Level.high) := fun h => h rfl

example : (1 : WithOne Level) * ↑Level.low = ↑Level.low := one_mul _

example : (↑Level.low : WithOne Level) * 1 = ↑Level.low := mul_one _

example : (↑Level.low : WithOne Level) * ↑Level.low = ↑Level.mid := by
  rw [← WithOne.coe_mul, level_mul]
  rfl

example (hmid : Valid Level.mid) : Valid Level.low :=
  valid_of_dvd (Dvd.intro .low ((level_mul _ _).trans rfl)) hmid

example (hmid : pcore Level.mid = ↑Level.mid) :
    ∃ d : Level, pcore Level.high = ↑d ∧ Level.mid ∣ d :=
  pcore_mono hmid (Dvd.intro .high ((level_mul _ _).trans rfl))

private def mergeSlot : Bool → Bool → Option Bool
  | true, true => none
  | a, b => some (a || b)

-- Independently compute the failed and successful partial products.
example : mergeSlot true true = none := rfl

example : mergeSlot false true = some true := rfl

example : ∃ R : ResourceAlgebra (Option Bool),
    R.mul (some true) (some true) = none ∧ R.mul (some false) (some true) = some true ∧
    R.mul none (some true) = none ∧ R.IsUnit (some false) ∧ ¬ R.IsUnit none ∧
    ¬ R.IsUnit (some true) ∧ R.pcore none = ↑(some false) := by
  obtain ⟨R, hmul, habsorb, hvalid, hunit, hcore⟩ := exists_of_partialCommMonoid mergeSlot false
    (by intro a; cases a <;> rfl)
    (by intro a b; cases a <;> cases b <;> rfl)
    (by intro a b c; cases a <;> cases b <;> cases c <;> rfl)
  have hcollision : R.mul (some true) (some true) = none := (hmul true true).trans rfl
  refine ⟨R, hcollision, (hmul false true).trans rfl, habsorb (some true), hunit, ?_, ?_, hcore _⟩
  · intro hnone
    have hinvalid : ¬ R.Valid none := by simpa using hvalid none
    exact hinvalid (ResourceAlgebra.isUnit_iff.mp hnone).1
  · intro hfull
    have h := (ResourceAlgebra.isUnit_iff.mp hfull).2.1 (some true)
    rw [hcollision] at h
    cases h

end Cslib.ResourceAlgebraTests
