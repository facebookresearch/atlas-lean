/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.PredictHiddenBit
import CSLibExt.Crypto.Framework.Averaging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for prediction from a distinguishing test

A test that recognizes a perfectly correlated bit and its negation give opposite extremal
biases. A biased joint law and a randomized predictor check that its agreement test accepts
an independent fair bit with probability `1/2`, not the probability of a correct prediction.
-/

namespace Cslib.Crypto.FrameworkTests.PredictHiddenBit

open Cslib.Crypto.Framework

private theorem fairCoin_average (F : Bool → PMF Bool) :
    winProb (fairCoin.bind F) = (winProb (F true) + winProb (F false)) / 2 := by
  have hf : (fairCoin false).toReal = 1 / 2 := by
    rw [toReal_apply_false, winProb_fairCoin]
    norm_num
  have ht : (fairCoin true).toReal = 1 / 2 := by
    have h := congrArg ENNReal.toReal (apply_true_add_apply_false fairCoin)
    rw [ENNReal.toReal_add (fairCoin.apply_ne_top _) (fairCoin.apply_ne_top _),
      ENNReal.toReal_one, hf] at h
    linarith
  rw [winProb_bind, tsum_fintype, Fintype.sum_bool, ht, hf]
  ring

private noncomputable def correlated : PMF (Bool × Bool) := twoPoint (true, true) (false, false)

private noncomputable def skew : PMF Bool :=
  (twoPoint true false).bind fun b => if b then PMF.pure true else twoPoint true false

private noncomputable def biasedJoint : PMF (Bool × Bool) := skew.map fun b => (b, b)

private noncomputable def predictor (z : Bool) : PMF Bool := if z then skew else PMF.pure true

-- The predictor always wins for equality and always loses for inequality;
-- the real acceptance probabilities are 1 and 0, and both fresh acceptance probabilities are 1/2.
example (reverse : Bool) :
    let D := fun z r : Bool => PMF.pure (if reverse then !(z == r) else z == r)
    let real := correlated.bind fun zb => D zb.1 zb.2
    let fresh := correlated.bind fun zb => fairCoin.bind (D zb.1)
    let wins := correlated.bind fun zb => fairCoin.bind fun r =>
      (D zb.1 r).map fun a => (if a then r else !r) == zb.2
    winProb wins = (if reverse then 0 else 1) ∧
      winProb real = (if reverse then 0 else 1) ∧ winProb fresh = 1 / 2 := by
  cases reverse <;>
    norm_num [correlated, winProb_twoPoint_bind, fairCoin_average, PMF.pure_map, winProb_pure]

-- Here `b = z = true` has probability 3/4. On that branch the guess is true with probability
-- 3/4; on the other branch the guess is always wrong. Agreement with a fresh bit is still fair.
example :
    let agree := fun z b => (predictor z).map (· == b)
    let real := biasedJoint.bind fun zb => agree zb.1 zb.2
    let fresh := biasedJoint.bind fun zb => fairCoin.bind (agree zb.1)
    winProb real = 9 / 16 ∧ winProb fresh = 1 / 2 := by
  have hhalf : winProb (twoPoint true false) = 1 / 2 := by
    simpa using winProb_twoPoint_bind true false PMF.pure
  norm_num [biasedJoint, predictor, skew, ← PMF.bind_pure_comp, Function.comp_def,
    PMF.bind_bind, winProb_twoPoint_bind, fairCoin_average, winProb_pure, hhalf]

-- Check both signed statements as seen by a client, with the experiments written out.
example :
    (let D := fun z r : Bool => PMF.pure (!(z == r))
     winProb (correlated.bind fun zb => fairCoin.bind fun r =>
       (D zb.1 r).map fun a => (if a then r else !r) == zb.2) - 1 / 2 =
       winProb (correlated.bind fun zb => D zb.1 zb.2) -
         winProb (correlated.bind fun zb => fairCoin.bind (D zb.1))) ∧
    (let agree := fun z b => (predictor z).map (· == b)
     let real := biasedJoint.bind fun zb => agree zb.1 zb.2
     let fresh := biasedJoint.bind fun zb => fairCoin.bind (agree zb.1)
     winProb real - winProb fresh = winProb real - 1 / 2) :=
  ⟨((hidden_bit_signed_gap_eq_prediction_bias correlated).1 (fun z r => PMF.pure (!(z == r)))).1,
    ((hidden_bit_signed_gap_eq_prediction_bias biasedJoint).2 predictor).1⟩

end Cslib.Crypto.FrameworkTests.PredictHiddenBit
