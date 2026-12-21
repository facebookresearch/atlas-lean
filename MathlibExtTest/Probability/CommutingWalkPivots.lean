/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommutingWalkPivots
import Mathlib.Tactic

/-! # Order-independent elimination of walk states

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. Vadhan describes a graph walk and its row evolution. Reward equations, pivot conditions and the commutation identity are proved here. -/

open MathlibExt.Probability.CommutingWalkPivots
namespace CommutingWalkPivotsTest

-- From state 0 go to state 1 with probability 1/2 or exit on 2. From 1 return to 0 with
-- probability 1/3 or exit on 3. Starting from 0 the exit on 2 has probability 3/5.
private noncomputable def P : Fin 4 → Fin 4 → ℝ :=
  ![![0,1/2,1/2,0],![1/3,0,0,2/3],![0,0,1,0],![1,0,0,0]]
example : pivot (pivot P 0) 1 3 2 = 3/5 ∧ pivot (pivot P 1) 0 3 2 = 3/5 := by
  norm_num [pivot,P]

-- Positive exit for each state individually is not sufficient to eliminate both: a closed
-- alternating two-cycle leaves the second pivot with a unit self-loop.
example : pivot (fun i j : Bool ↦ if i=j then 0 else 1) false true true = 1 := by norm_num [pivot]
example : pivot (fun i j : Bool ↦ if i=j then 0 else 1) true false false = 1 := by norm_num [pivot]

-- Why the two pivots must be distinct: in the stochastic chain `0 → 2`, `1 → 0`, `2 → 2`,
-- pivoting twice at the same state `0` raises the raw `1 → 2` entry from `1` to `2`.
private noncomputable def R : Fin 3 → Fin 3 → ℝ := ![![0,0,1],![1,0,0],![0,0,1]]
example : pivot R 0 1 2 = 1 ∧ pivot (pivot R 0) 0 1 2 = 2 := by norm_num [pivot,R]

-- Two transient states with nonzero holding probabilities: eliminating `0` then `1`, or `1`
-- then `0`, gives the same survivor row from state `2`, and it sums to one over `{2, 3}`.
private noncomputable def Q : Fin 4 → Fin 4 → ℝ :=
  ![![1/4,1/4,1/2,0],![1/3,1/3,0,1/3],![1/2,0,1/4,1/4],![0,0,0,1]]
example : pivot (pivot Q 0) 1 2 2 = 13/20 ∧ pivot (pivot Q 0) 1 2 3 = 7/20 ∧
    pivot (pivot Q 1) 0 2 2 = 13/20 ∧ pivot (pivot Q 1) 0 2 3 = 7/20 := by
  norm_num [pivot,Q]
example : (∑ j ∈ (Finset.univ.erase 0).erase 1, pivot (pivot Q 0) 1 2 j) = 1 := by
  refine (stochastic_two Q (fun i j => ?_) (fun i => ?_) 0 1 (by decide) (by norm_num [Q])
    (by norm_num [Q]) (by norm_num [Q]) 2).2.1
  · fin_cases i <;> fin_cases j <;> norm_num [Q]
  · fin_cases i <;> norm_num [Q, Fin.sum_univ_four]

-- Recovery with a nonzero reward: for the two-state table with off-diagonal entries `1/2` and
-- reward `1`, the reduced equation at state `1` and the recovery formula at state `0` give the
-- solution `u = (2, 2)` of the full system.
private noncomputable def T : Fin 2 → Fin 2 → ℝ := ![![0,1/2],![1/2,0]]
example : ∀ i, (![2,2] : Fin 2 → ℝ) i = (![1,1] : Fin 2 → ℝ) i + ∑ j, T i j * ![2,2] j := by
  refine (eliminate T ![1,1] ![2,2] 0 (by norm_num [T])).mpr ⟨?_, fun i hi => ?_⟩
  · have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [this]; norm_num [T]
  · have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [this] at hi ⊢; rw [Finset.mem_singleton.mp hi]; norm_num [T, reward, pivot]

end CommutingWalkPivotsTest
