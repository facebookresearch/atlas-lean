/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.AlternatingMeasurement

/-!
# Tests: alternating measurements of two projectors

Concrete histories for the branch vector, its weight and the agreement counter. With `P = 1`
and `D = 0`, the history `[true, false]` keeps a unit state with weight `1` while the reversed
history has weight `0`, which catches a swapped projector order; the counter compares only
adjacent outcomes and never an initial outcome.

These are direct regression examples for the library definitions, not examples taken from
Marriott and Watrous.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.AlternatingMeasurementTests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

/-- With `P = 1` and `D = 0`, the history `[true, false]` leaves the state unchanged. -/
example (φ : Fin (2 ^ 1) → ℂ) :
    altMeasChain (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) 0 [true, false] φ = φ := by
  simp

/-- Its weight on the unit state `|0⟩` is `1`. -/
example : altMeasProb (N := 1) 1 0 (zeroState 1) 2 ![true, false] = 1 := by
  simp [altMeasProb, List.ofFn_succ, sqNorm_zeroState]

/-- The reversed history `[false, true]` has weight `0`: the complement of `P = 1` kills the
state. -/
example : altMeasProb (N := 1) 1 0 (zeroState 1) 2 ![false, true] = 0 := by
  simp [altMeasProb, List.ofFn_succ, sqNorm]

/-- The second outcome uses `D`: with `P = 1` and `D = 0`, the history `[true, true]` has
weight `0`. -/
example : altMeasProb (N := 1) 1 0 (zeroState 1) 2 ![true, true] = 0 := by
  simp [altMeasProb, List.ofFn_succ, sqNorm]

/-- `[true, true, false]` has one agreement: only adjacent outcomes are compared. -/
example : altMeasAgreements [true, true, false] = 1 := by decide

/-- A single outcome is not compared with an initial outcome. -/
example : altMeasAgreements [true] = 0 := by decide

/-- A constant history of length `4` has `3` agreements. -/
example : altMeasAgreements [false, false, false, false] = 3 := by decide

/-- An alternating history has no agreement. -/
example : altMeasAgreements [true, false, true, false] = 0 := by decide

end Cslib.Complexity.Classes.QMA.AlternatingMeasurementTests
