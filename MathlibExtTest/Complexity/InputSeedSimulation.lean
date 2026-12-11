/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.InputSeedSimulation
import Mathlib.Tactic.NormNum

/-!
# Marginal uniformity does not suffice when the tape comes from the input

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.5(3), p. 271, assumes *strong* pseudorandomness.
This finite example shows the necessity of testing the joint seed/tape comparison. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.Complexity.InputSeedSimulation Finset

namespace InputSeedSimulationTest

/-- **Perfect output-only fooling, but every simulated answer is wrong.** For a uniform
ternary seed take the identity tape map. The procedure outputs true if seed and tape are equal;
the target and independent reference always output false. On independent tapes each input has
error one third, versus error one on the generated tape. The joint comparison detects exactly
two thirds of a gap. This attains the finite simulation bound with a perfect reference.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.5, p. 271, distinguishes strong tests by exposing the
seed. The identity table is a finite diagnostic, not a stretching generator from the exercise. -/
theorem diagonal :
    let G := fun s : Fin 3 ↦ s
    let run := fun (x : Fin 3 × Unit) (r : Fin 3) ↦ decide (x.1 = r)
    let ref := fun (_ : Fin 3 × Unit) (_ : Unit) ↦ false
    let D := compareRuns run ref () ()
    (∀ test : Fin 3 → Bool, mean (fun s ↦ loss (test (G s)) false) =
      mean (fun r ↦ loss (test r) false)) ∧
      (∀ x, mean (fun r ↦ loss (run x r) false) = 1 / 3) ∧
      mean (fun x ↦ loss (simulate G run x) false) = 1 ∧
      ∀ ε : ℝ, Strong G {D} ε ↔ 2 / 3 ≤ ε := by
  intro G run ref D
  have hf (s r : Fin 3) : loss (decide (s = r)) false = if s = r then 1 else 0 := by
    by_cases h : s = r <;> simp [loss, h]
  have hm (x : Fin 3 × Unit) : mean (fun r ↦ loss (run x r) false) = 1 / 3 := by
    simp [run, mean, hf, Finset.sum_ite_eq]
  have hd (s r : Fin 3) : loss (D s r) false = loss (run (s, ()) r) false := by
    simp [D, compareRuns, ref]
  refine ⟨fun _ ↦ rfl, hm, ?_, ?_⟩
  · norm_num [mean, simulate, G, run, loss]
  · intro ε; simp only [Strong, Set.mem_singleton_iff, forall_eq, hd, hm]
    norm_num [mean, run, G, loss]

end InputSeedSimulationTest
