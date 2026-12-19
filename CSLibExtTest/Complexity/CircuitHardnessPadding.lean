/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CircuitHardnessPadding
import Mathlib.Tactic

/-! # Non-power lengths and a tail-sensitive test circuit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.2, p. 270. The numerical lengths, test families and
explicit circuit below check the padding construction here and are not examples in the exercise.
-/

open CircuitHardnessPadding Cslib.Circuits

private def anyBit (n : ℕ) (x : Fin n → Bool) : Bool := decide (∃ i, x i = true)
private def third (n : ℕ) (i : Fin n) : Bool := decide (i.val = 2)

-- Adjacent to a square the retained length changes. Padding still does real work at length 8.
example : padded 2 (by decide) anyBit 8 (third 8) = false ∧
    padded 2 (by decide) anyBit 9 (third 9) = true ∧
    padded 2 (by decide) anyBit 8 (fun i => decide (i.val = 1)) = true := by decide

example : evaluate 2 (fun n x => (anyBit n x, 2 ^ (n ^ 2))) 8 (third 8) = (false, 24) ∧
    evaluate 2 (fun n x => (anyBit n x, 2 ^ (n ^ 2))) 9 (third 9) = (true, 521) := by decide

private def basis : Signature where
  Op := Bool
  Arity := fun _ => 0
private def interp : Interpretation basis Bool := fun op _ => op
private def lastWire : Circuit basis 3 1 := Circuit.wiring basis (fun _ => 2)

-- With no original inputs the aliasing trick is unavailable. A genuine shared true gate feeds
-- all three wires; forcing false instead changes the result of the very same outer circuit.
example (x : Fin 0 → Bool) (b : Bool) :
    (lastWire.comp (tailBus 0 3 (σ := basis) b rfl)).size = 1 ∧
    (lastWire.comp (tailBus 0 3 (σ := basis) b rfl)).eval interp x 0 = b := by
  obtain ⟨hc, he⟩ := fixed_tail interp lastWire 0 b rfl
  exact ⟨hc, congrFun (he x) 0⟩

-- A transported linear exponent is already much smaller at this perfect square.
example : 2 ^ Nat.nthRoot 2 100 < 2 ^ (100 / 4) := by decide
