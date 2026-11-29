/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.CircuitValue
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation

/-!
# Finite-horizon MDPs evaluate monotone circuits: tests

Two circuits on the inputs `(x₀, x₁) = (true, false)`, evaluated over `ℚ` at horizon `|C|` by
kernel-checked proof:
* `x₀ ∧ x₁` (a false circuit): the and gate is a chance node that reaches the false input `x₁` with
  probability `1/2`, so the optimal value is `-1/2`;
* `x₀ ∨ (x₀ ∧ x₁)` (a true circuit): the or gate chooses `x₀`, so the optimal value is `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.CircuitValueTest

open Cslib.Complexity.Classes Cslib.Algorithms.Lean.MarkovDecision.CircuitValue

/-- The circuit `x₀ ∧ x₁`: gates `x₀`, `x₁` and `and(0, 1)`. -/
def andCircuit : List (ACGate 2) := [.var 0, .var 1, .andGate [0, 1]]

/-- `x₀ ∧ x₁` on `(true, false)` is false: the optimal value at horizon `3` is `-1/2`. -/
theorem valueIteration_andCircuit :
    valueIteration (ptMDP (K := ℚ) andCircuit ![true, false]) 1 3 (fun _ => 0)
      (ptStart andCircuit (List.cons_ne_nil _ _)) = -1 / 2 := by
  decide +kernel

/-- The circuit `x₀ ∨ (x₀ ∧ x₁)`: gates `x₀`, `x₁`, `and(0, 1)` and `or(0, 2)`. -/
def orCircuit : List (ACGate 2) := [.var 0, .var 1, .andGate [0, 1], .orGate [0, 2]]

/-- `x₀ ∨ (x₀ ∧ x₁)` on `(true, false)` is true: the optimal value at horizon `4` is `0`. -/
theorem valueIteration_orCircuit :
    valueIteration (ptMDP (K := ℚ) orCircuit ![true, false]) 1 4 (fun _ => 0)
      (ptStart orCircuit (List.cons_ne_nil _ _)) = 0 := by
  decide +kernel

#print axioms pt87_finiteHorizon_iff
#print axioms pt87_finiteHorizon_policy_iff

end Cslib.Algorithms.Lean.MarkovDecision.CircuitValueTest
