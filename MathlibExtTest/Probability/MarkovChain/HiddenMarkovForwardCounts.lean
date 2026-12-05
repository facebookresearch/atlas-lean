/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.HiddenMarkovForwardCounts
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for forward-only expected counts of hidden Markov models

Two models with a start state `0`, emitting states `1` and `2`, an end state `3` and letters
`Bool`, read on the letters $x_1 = \mathrm{true}$, $x_2 = \mathrm{false}$:

* `toy`, with probabilities in `ℝ`: the complete state paths through `1 1`, `1 2`, `2 1`, `2 2`
  have probabilities `6/512`, `9/512`, `1/512`, `6/512`, so `P(X) = 22/512 = 11/256`;
* `natToy`, the same model with integer weights (`512` times the path probabilities), on which
  the definitions are evaluated by brute force over all state paths.
-/

@[expose] public section

namespace MathlibExtTest.Probability.MarkovChain.HiddenMarkovForwardCounts

open MathlibExt.Probability.HiddenMarkovForwardCounts StartEndHMM

/-- A four-state model with start state `0`, end state `3`, and states `1`, `2` reading
`true` with probabilities `3/4` and `1/4`. -/
noncomputable def toy : StartEndHMM (Fin 4) Bool ℝ where
  start := 0
  stop := 3
  trans := ![![0, 1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 4, 1 / 4], ![0, 1 / 4, 1 / 2, 1 / 4],
    ![0, 0, 0, 0]]
  emit := ![fun _ => 0, fun b => if b then 3 / 4 else 1 / 4, fun b => if b then 1 / 4 else 3 / 4,
    fun _ => 0]

/-- The same model with integer weights. -/
def natToy : StartEndHMM (Fin 4) Bool ℕ where
  start := 0
  stop := 3
  trans := ![![0, 1, 1, 0], ![0, 2, 1, 1], ![0, 1, 2, 1], ![0, 0, 0, 0]]
  emit := ![fun _ => 0, fun b => if b then 3 else 1, fun b => if b then 1 else 3, fun _ => 0]

/-- The letters `x 1 = true` and `x k = false` otherwise (`x 0` is not used). -/
def obs : ℕ → Bool := fun k => decide (k = 1)

/-! ## Counts along a path -/

example : transCount (1 : Fin 4) 1 3 ![0, 1, 1, 1] = 2 := by decide

example : transCount (0 : Fin 4) 2 3 ![0, 1, 1, 1] = 0 := by decide

example : transCount (1 : Fin 4) 3 3 ![0, 1, 2, 3] = 0 := by decide

example : emitCount obs (1 : Fin 4) true 2 ![0, 1, 1] = 1 := by decide

example : emitCount obs (1 : Fin 4) false 2 ![0, 1, 1] = 1 := by decide

example : emitCount obs (2 : Fin 4) true 2 ![0, 1, 1] = 0 := by decide

/-! ## Path probabilities -/

example : toy.pathProb obs 2 ![0, 1, 2] = 9 / 128 := by
  norm_num [pathProb, Fin.prod_univ_two, toy, obs]

example : toy.pathProb obs 0 ![2] = 1 := by
  simp [pathProb]

example : toy.completeProb obs 2 ![0, 1, 2, 3] = 9 / 512 := by
  norm_num [completeProb, pathProb, Fin.prod_univ_two, Fin.init, toy, obs,
    show (Fin.last (2 + 1) : Fin (2 + 1 + 1)) = 3 from rfl]

/-! ## Brute force over all state paths with integer weights -/

example : natToy.forwardProb obs 1 1 = 3 := by decide +kernel

example : natToy.forwardProb obs 2 2 = 15 := by decide +kernel

example : natToy.transPathSum obs 1 1 2 1 = 6 := by decide +kernel

example : natToy.emitPathSum obs 2 false 2 2 = 15 := by decide +kernel

example : natToy.seqProb obs 2 = 22 := by decide +kernel

example : natToy.seqTransPathSum obs 2 1 1 = 6 := by decide +kernel

example : natToy.seqTransPathSum obs 2 0 1 = 15 := by decide +kernel

example : natToy.seqTransPathSum obs 2 1 3 = 7 := by decide +kernel

example : natToy.seqEmitPathSum obs 2 1 true = 15 := by decide +kernel

example : natToy.seqEmitPathSum obs 2 2 false = 15 := by decide +kernel

/-! ## The sweeps, evaluated directly -/

example :
    natToy.transSweep obs 1 3 2 = (natToy.forwardProb obs 2, natToy.transPathSum obs 1 3 2) := by
  decide +kernel

example : natToy.transFinish 1 3 (natToy.transSweep obs 1 3 2) = (22, 7) := by decide +kernel

example : natToy.transFinish 0 1 (natToy.transSweep obs 0 1 2) = (22, 15) := by decide +kernel

example : natToy.emitFinish (natToy.emitSweep obs 2 false 2) = (22, 15) := by decide +kernel

example : natToy.emitFinish (natToy.emitSweep obs 1 true 2) = (22, 15) := by decide +kernel

example : (toy.transStep 1 1 true (fun m => if m = 0 then 1 else 0, fun _ => 0)).1 1 = 3 / 8 := by
  norm_num [transStep, Fin.sum_univ_four, toy]

example : (toy.transStep 1 1 false (fun m => if m = 1 then 1 else 0, fun _ => 0)).2 1 = 1 / 8 := by
  norm_num [transStep, Fin.sum_univ_four, toy]

example : (toy.transSweep obs 1 1 2).2 1 = 3 / 64 := by
  norm_num [transSweep, transStep, Fin.sum_univ_four, toy, obs]

example : toy.transFinish 1 3 (fun m => if m = 1 then 1 else 0, fun _ => 0) = (1 / 4, 1 / 4) := by
  norm_num [transFinish, Fin.sum_univ_four, toy]

example : (toy.emitStep 2 false false (fun m => if m = 1 then 1 else 0, fun _ => 0)).2 2 =
    3 / 16 := by
  norm_num [emitStep, Fin.sum_univ_four, toy]

example : (toy.emitSweep obs 2 false 2).2 2 = 15 / 128 := by
  norm_num [emitSweep, emitStep, Fin.sum_univ_four, toy, obs]

example : toy.emitFinish (fun m => if m = 2 then 1 else 0, fun m => if m = 1 then 2 else 0) =
    (1 / 4, 1 / 2) := by
  norm_num [emitFinish, Fin.sum_univ_four, toy]

/-! ## Values through the recursions -/

example : toy.forwardProb obs 2 1 = 7 / 128 := by
  simp only [forwardProb_succ, forwardProb_zero, Fin.sum_univ_four]
  norm_num [toy, obs]

example : toy.transPathSum obs 1 1 2 1 = 3 / 64 := by
  simp only [transPathSum_succ, transPathSum_zero, forwardProb_succ, forwardProb_zero,
    Fin.sum_univ_four]
  norm_num [toy, obs]

/-- A path ending in `2` at position `2` gains one reading of `false` in `2` whatever its state
at position `1`: the value is the full forward probability `15/128`. -/
example : toy.emitPathSum obs 2 false 2 2 = 15 / 128 := by
  simp only [emitPathSum_succ, emitPathSum_zero, forwardProb_succ, forwardProb_zero,
    Fin.sum_univ_four]
  norm_num [toy, obs]

example : toy.seqProb obs 2 = 11 / 256 := by
  simp only [seqProb_eq_sum_forwardProb, forwardProb_succ, forwardProb_zero, Fin.sum_univ_four]
  norm_num [toy, obs]

example : toy.seqTransPathSum obs 2 1 1 = 3 / 256 := by
  simp only [seqTransPathSum_eq, transPathSum_succ, transPathSum_zero, forwardProb_succ,
    forwardProb_zero, Fin.sum_univ_four]
  norm_num [toy, obs]

/-- The transition into the end state is counted by the termination term. -/
example : toy.seqTransPathSum obs 2 1 3 = 7 / 512 := by
  simp only [seqTransPathSum_eq, transPathSum_succ, transPathSum_zero, forwardProb_succ,
    forwardProb_zero, Fin.sum_univ_four]
  norm_num [toy, obs]

/-- The transition out of the start state is counted at the first position. -/
example : toy.seqTransPathSum obs 2 0 1 = 15 / 512 := by
  simp only [seqTransPathSum_eq, transPathSum_succ, transPathSum_zero, forwardProb_succ,
    forwardProb_zero, Fin.sum_univ_four]
  norm_num [toy, obs]

example : toy.seqEmitPathSum obs 2 1 true = 15 / 512 := by
  simp only [seqEmitPathSum_eq, emitPathSum_succ, emitPathSum_zero, forwardProb_succ,
    forwardProb_zero, Fin.sum_univ_four]
  norm_num [toy, obs]

/-! ## One Baum-Welch iteration on one training sequence -/

/-- From state `1` the expected transitions are `0, 6, 9, 7` (in units of `1/512`), so
`T_new 1 1 = 6/22`. -/
example : toy.baumWelchTrans (fun _ : Unit => 2) (fun _ => obs) 1 1 = 3 / 11 := by
  simp only [baumWelchTrans, Fintype.sum_unique, Fin.sum_univ_four, seqTransPathSum_eq,
    seqProb_eq_sum_forwardProb, transPathSum_succ, transPathSum_zero, forwardProb_succ,
    forwardProb_zero]
  norm_num [toy, obs]

/-- State `1` reads `true` with expected count `15` and `false` with `7` (in units of `1/512`),
so `E_new 1 true = 15/22`. -/
example : toy.baumWelchEmit (fun _ : Unit => 2) (fun _ => obs) 1 true = 15 / 22 := by
  simp only [baumWelchEmit, Fintype.sum_unique, Fintype.sum_bool, seqEmitPathSum_eq,
    seqProb_eq_sum_forwardProb, emitPathSum_succ, emitPathSum_zero, forwardProb_succ,
    forwardProb_zero, Fin.sum_univ_four]
  norm_num [toy, obs]

/-- The update computed from the sweeps alone. -/
example : toy.baumWelchTrans (fun _ : Unit => 2) (fun _ => obs) 1 1 =
    (∑ _X : Unit, (toy.transFinish 1 1 (toy.transSweep obs 1 1 2)).2 /
        (toy.transFinish 1 1 (toy.transSweep obs 1 1 2)).1) /
      ∑ j', ∑ _X : Unit, (toy.transFinish 1 j' (toy.transSweep obs 1 j' 2)).2 /
        (toy.transFinish 1 j' (toy.transSweep obs 1 j' 2)).1 :=
  toy.baumWelchTrans_eq_sweep _ _ 1 1

end MathlibExtTest.Probability.MarkovChain.HiddenMarkovForwardCounts
