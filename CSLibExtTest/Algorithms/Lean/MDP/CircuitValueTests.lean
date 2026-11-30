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

Both fixtures are also shown well-formed, monotone and fan-in two, and the policy
form of the reduction is applied to each.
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

/-- `andCircuit` is well-formed: its only references are to the two earlier input gates. -/
theorem andCircuit_wellFormed : WellFormedCircuit andCircuit := by
  intro j hj
  simp only [andCircuit, List.length_cons, List.length_nil] at hj
  have h3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · change ∀ a ∈ ([] : List ℕ), a < 0
    decide
  · change ∀ a ∈ ([] : List ℕ), a < 1
    decide
  · change ∀ a ∈ [0, 1], a < 2
    decide

/-- `andCircuit` is monotone: it has only input and and gates. -/
theorem andCircuit_monotone : IsMonotoneCircuit andCircuit := by
  intro g hg
  simp only [andCircuit, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

/-- The and gate of `andCircuit` has exactly two references. -/
theorem andCircuit_fanInTwo : IsFanInTwo andCircuit := by
  intro g hg
  simp only [andCircuit, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

/-- `orCircuit` is well-formed: every gate references only earlier gates. -/
theorem orCircuit_wellFormed : WellFormedCircuit orCircuit := by
  intro j hj
  simp only [orCircuit, List.length_cons, List.length_nil] at hj
  have h4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl
  · change ∀ a ∈ ([] : List ℕ), a < 0
    decide
  · change ∀ a ∈ ([] : List ℕ), a < 1
    decide
  · change ∀ a ∈ [0, 1], a < 2
    decide
  · change ∀ a ∈ [0, 2], a < 3
    decide

/-- `orCircuit` is monotone: it has only input, and and or gates. -/
theorem orCircuit_monotone : IsMonotoneCircuit orCircuit := by
  intro g hg
  simp only [orCircuit, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

/-- Both binary gates of `orCircuit` have exactly two references. -/
theorem orCircuit_fanInTwo : IsFanInTwo orCircuit := by
  intro g hg
  simp only [orCircuit, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

/-- Since `orCircuit` evaluates to true on `(true, false)`, some Markov policy has
nonnegative 4-stage value at the start state, by `pt87_finiteHorizon_policy_iff`. -/
theorem exists_policy_orCircuit :
    ∃ π : ℕ → Option (Fin orCircuit.length) → Bool,
      0 ≤ nStageValue (ptMDP (K := ℚ) orCircuit ![true, false]) 1 π 4
        (fun _ => 0) (ptStart orCircuit (List.cons_ne_nil _ _)) := by
  have hT : orCircuit.length ≤ 4 := by decide +kernel
  have heval : (circuitEval orCircuit ![true, false]).getLast? = some true := by
    decide +kernel
  exact (pt87_finiteHorizon_policy_iff (K := ℚ) orCircuit ![true, false]
    orCircuit_wellFormed orCircuit_monotone orCircuit_fanInTwo
    (List.cons_ne_nil _ _) 4 hT).mpr heval

/-- Since `andCircuit` evaluates to false on `(true, false)`, no Markov policy has
nonnegative 3-stage value at the start state, by `pt87_finiteHorizon_policy_iff`. -/
theorem not_exists_policy_andCircuit :
    ¬ ∃ π : ℕ → Option (Fin andCircuit.length) → Bool,
      0 ≤ nStageValue (ptMDP (K := ℚ) andCircuit ![true, false]) 1 π 3
        (fun _ => 0) (ptStart andCircuit (List.cons_ne_nil _ _)) := by
  have hT : andCircuit.length ≤ 3 := by decide +kernel
  have heval : (circuitEval andCircuit ![true, false]).getLast? ≠ some true := by
    decide +kernel
  intro hex
  have hiff := pt87_finiteHorizon_policy_iff (K := ℚ) andCircuit ![true, false]
    andCircuit_wellFormed andCircuit_monotone andCircuit_fanInTwo
    (List.cons_ne_nil _ _) 3 hT
  exact heval (hiff.mp hex)

#print axioms pt87_finiteHorizon_iff
#print axioms pt87_finiteHorizon_policy_iff

end Cslib.Algorithms.Lean.MarkovDecision.CircuitValueTest
