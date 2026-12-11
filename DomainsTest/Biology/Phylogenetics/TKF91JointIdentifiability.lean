/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TKF91JointIdentifiability

/-! # Tests for the binary model without immigration -/

@[expose] public section

open TKF91 MathlibExt.Probability.LinearBirthDeath

-- Extinction is absorbing: there is no immortal link generating new letters.
example (b d ν p t : ℝ) (s : Bool) : wordProb b d ν p t [] [s] = 0 := by
  simp [wordProb]

-- Both sides of the critical line, with unknown root length and unequal base frequencies.
example : decodeLength (lengthMoments (fun n => sumWords n
    (wordProb 3 1 2 (1 / 4) 2 [false, true]))) = (2, 2, 6) := by
  convert decodeLength_wordProb (b := 3) (d := 1) (t := 2) (by norm_num) (by norm_num)
    (by norm_num) 2 (1 / 4) (x := [false, true]) (by decide) using 1 <;> norm_num

example : decodeLength (lengthMoments (transitionProb 1 3 2 4)) = (4, 6, 2) := by
  convert decodeLength_lengthMoments (b := 1) (d := 3) (t := 2) (by norm_num) (by norm_num)
    (by norm_num) (M := 4) (by decide) using 1 <;> norm_num

-- The critical process started at length 3 has second moment 9 + 2·3·2·4 = 57.
example : (lengthMoments (transitionProb 2 2 4 3)).2.1 = 57 := by
  have h := (balanced_lengthMoments (d := 2) (t := 4) (by norm_num) (by norm_num)
    (M := 3) (by decide)).2.1
  norm_num at h ⊢
  exact h

-- A zero shared stem makes the leaf lengths independent even for unequal pendant times.
example (b d u v : ℝ) (i j : ℕ) : pairLengthProb b d 0 u v 1 (i, j) =
    transitionProb b d u 1 i * transitionProb b d v 1 j := by
  simp [pairLengthProb, transitionProb_one_left, prob_zero_time, ite_mul]
