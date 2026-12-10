/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.RewardPathLaw
import Mathlib.Tactic.NormNum

/-!
# Tests for the finite-horizon laws of Markov chains with transition rewards

A two-state chain that moves from state `0` to state `1` with probability `1/2` and stays at the
absorbing state `1`, paying a reward with law `ν` on every transition out of `0` and nothing out of
`1`: the probability of the path `0, 1` with its reward in `B`, the law of the state at time `2`,
and the point mass from the absorbing state.
-/

namespace MathlibExtTest.Probability.MarkovChain.RewardPathLaw

open MeasureTheory Set MathlibExt.Probability.MarkovChain.RewardPathLaw

noncomputable section

-- The transition matrix: from `0` to `0` or `1` with probability `1/2` each; `1` is absorbing.
def P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 1 / 2, 1]

-- The reward laws: `ν` out of `0`, nothing out of `1`.
def q (ν : Measure ℝ) : Fin 2 → Fin 2 → Measure ℝ := fun _ j =>
  if j = 0 then ν else Measure.dirac 0

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] (i j : Fin 2) :
    IsProbabilityMeasure (q ν i j) := by
  unfold q
  split_ifs <;> infer_instance

theorem P_nonneg (i j : Fin 2) : 0 ≤ P i j := by
  fin_cases i <;> fin_cases j <;> norm_num [P]

-- The path `0, 1` with its reward in `B` has probability `P 1 0 · ν B = ν B / 2`.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] {B : Set ℝ} (hB : MeasurableSet B) :
    pathLaw P (q ν) 1 0 ({![0, 1]} ×ˢ univ.pi ![B]) = ENNReal.ofReal (1 / 2) * ν B := by
  rw [pathLaw_singleton_prod_pi 1 0 ![0, 1] fun t => by fin_cases t; exact hB]
  simp [P, q]

-- At time `2` the chain is at `1` with probability `(P ^ 2) 1 0 = 3/4`.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    pathLaw P (q ν) 2 0 {z | z.1 (Fin.last 2) = 1} = ENNReal.ofReal (3 / 4) := by
  rw [pathLaw_state_last P_nonneg]
  norm_num [P, sq, Matrix.mul_apply, Fin.sum_univ_two]

-- From the absorbing state the law is the point mass at the constant path.
example (ν : Measure ℝ) (n : ℕ) :
    pathLaw P (q ν) n 1 = Measure.dirac (fun _ => 1, fun _ => 0) :=
  pathLaw_of_absorbing 1 (fun s' => by fin_cases s' <;> simp [P]) (by simp [q]) n

end

end MathlibExtTest.Probability.MarkovChain.RewardPathLaw
