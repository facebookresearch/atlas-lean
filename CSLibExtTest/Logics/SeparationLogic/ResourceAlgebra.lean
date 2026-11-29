/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.ResourceAlgebra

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

local instance : ResourceAlgebra Level where
  mul := combine
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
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

-- The ordinary carrier supplies the extension witness, not the adjoined no-frame element.
example : ¬ Level.low ∣ Level.low := by
  intro h
  obtain ⟨x, hx⟩ := exists_eq_mul_right_of_dvd h
  cases x <;> cases hx

example : Level.mid ∣ Level.high := Dvd.intro .high rfl

-- These concrete expected values are computed in the test model, not through imported fields.
example : core Level.low = 1 := rfl

example : core Level.mid = ↑Level.mid := rfl

example : core Level.high = ↑Level.high := rfl

example : Level.mid * Level.mid = Level.mid := rfl

example : Level.low * Level.mid * Level.high = Level.high := rfl

example : Level.high * Level.mid = Level.mid * Level.high := rfl

example : levelValid Level.mid := by intro h; cases h

example : ¬ levelValid (combine Level.mid Level.high) := fun h => h rfl

example : (1 : WithOne Level) * ↑Level.low = ↑Level.low := one_mul _

example : (↑Level.low : WithOne Level) * 1 = ↑Level.low := mul_one _

example : (↑Level.low : WithOne Level) * ↑Level.low = ↑Level.mid :=
  (WithOne.coe_mul _ _).symm

example (hmid : Valid Level.mid) : Valid Level.low :=
  valid_of_dvd (Dvd.intro .low rfl) hmid

example (hmid : pcore Level.mid = ↑Level.mid) :
    ∃ d : Level, pcore Level.high = ↑d ∧ Level.mid ∣ d :=
  pcore_mono hmid (Dvd.intro .high rfl)

private def mergeSlot : Bool → Bool → Option Bool
  | true, true => none
  | a, b => some (a || b)

-- Independently compute the failed and successful partial products.
example : mergeSlot true true = none := rfl

example : mergeSlot false true = some true := rfl

example : ∃ R : ResourceAlgebra (Option Bool),
    R.mul (some true) (some true) = none ∧ R.mul (some false) (some true) = some true ∧
    R.mul none (some true) = none ∧ ¬ R.Valid none ∧ R.Valid (some false) ∧
    (∀ a, R.mul (some false) a = a) ∧ R.pcore (some false) = ↑(some false) ∧
    R.pcore none = ↑(some false) := by
  obtain ⟨R, hmul, habsorb, hvalid, hunit, hcore⟩ := exists_of_partialCommMonoid mergeSlot false
    (by intro a; cases a <;> rfl)
    (by intro a b; cases a <;> cases b <;> rfl)
    (by intro a b c; cases a <;> cases b <;> cases c <;> rfl)
  refine ⟨R, (hmul true true).trans rfl, (hmul false true).trans rfl, habsorb (some true),
    ?_, (hvalid _).mpr rfl, hunit, hcore _, hcore _⟩
  simpa using hvalid none

end Cslib.ResourceAlgebraTests
