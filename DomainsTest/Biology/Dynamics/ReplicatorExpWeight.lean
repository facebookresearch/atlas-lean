/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReplicatorExpWeight

/-! Tests for the bridge between the exponential fitness step and `expWeight`: the sign
convention on a concrete state (gain `-η ℓ` gives the Hedge point, gain `+η ℓ` does not), and
the equal-fitness case recovered through `expWeight_const`. -/

open Real

namespace DomainsTest.Biology.Dynamics.ReplicatorExpWeight

open Domains.Biology.Dynamics.ReplicatorExpStep Domains.Biology.Dynamics.ReplicatorExpWeight
open MathlibExt.GameTheory.OptimisticHedge

/-- Gain `(0, -log 2)`, the Hedge gain for loss `(0, 1)` at rate `log 2`, takes the uniform
state to `(2/3, 1/3)`. -/
example : expWeight ![1 / 2, 1 / 2] ![0, -log 2] = ![2 / 3, 1 / 3] := by
  have h : exp (-log 2) = 1 / 2 := by rw [exp_neg, exp_log (by norm_num), one_div]
  funext i
  fin_cases i <;> simp [expWeight, Fin.sum_univ_two, h] <;> norm_num

/-- **Sign control.** The opposite gain `(0, log 2)` gives first coordinate `1/3` instead. -/
example : expWeight ![1 / 2, 1 / 2] ![0, log 2] 0 = 1 / 3 := by
  simp [expWeight, Fin.sum_univ_two, exp_log (show (0 : ℝ) < 2 by norm_num)]
  norm_num

/-- Normalized Hedge with loss `(0, 1)` at rate `log 2` lands on the same `(2/3, 1/3)`. -/
example : (fun i => Cslib.MachineLearning.Hedge.update (log 2) ![1 / 2, 1 / 2] ![0, 1] i /
    Cslib.MachineLearning.Hedge.total (Cslib.MachineLearning.Hedge.update (log 2)
      ![1 / 2, 1 / 2] ![0, 1])) 0 = 2 / 3 := by
  rw [hedge_div_total_eq_expWeight]
  have h : exp (-log 2) = 1 / 2 := by rw [exp_neg, exp_log (by norm_num), one_div]
  simp [expWeight, Fin.sum_univ_two, h]
  norm_num

/-- Equal fitness through `expWeight_const`, in agreement with `expStep_of_fitness_eq`. -/
example (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (η : ℝ) (p : Fin 3 → ℝ) (hp : ∑ i, p i = 1) (c : ℝ)
    (hc : ∀ i, f p i = c) : expStep f η p = p := by
  rw [expStep_eq_expWeight]
  exact expWeight_const hp fun i => by rw [hc]

/-- **Nonconstant fitness.** For the fitness `(2 p₀, 0)` of the payoff matrix `!![2, 0; 0, 0]`,
the step of size `log 2` from `(1/2, 1/2)` is `expWeight` with gain `(log 2, 0)`, which is
`(2/3, 1/3)` by `expStep_half`. -/
example : expWeight ExpStepCounterexample.half ![log 2, 0] = ![2 / 3, 1 / 3] := by
  rw [← ExpStepCounterexample.expStep_half, expStep_eq_expWeight]
  congr 1
  funext i
  fin_cases i <;> simp [ExpStepCounterexample.fitness, ExpStepCounterexample.half]

end DomainsTest.Biology.Dynamics.ReplicatorExpWeight
