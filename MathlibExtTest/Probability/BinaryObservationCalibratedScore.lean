/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BinaryObservationCalibratedScore
import Mathlib.Tactic

/-! # Optimal unbiased correction of a noisy oracle bit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan estimates the average of directly queried scores. The noisy-response correction and its fixed-prior quadratic risk optimum are derived for a supplied channel here. -/

open MathlibExt.Probability.BinaryObservationCalibratedScore Finset
namespace BinaryObservationCalibratedScoreTest
-- A quarter-error symmetric channel at a fair prior has mixture probabilities one half.
-- The information is one: unlike a posterior estimate, the unbiased true-response score is 3/2.
private noncomputable def p (y : Bool) : ℝ := if y then 1/4 else 3/4
private noncomputable def q (y : Bool) : ℝ := if y then 3/4 else 1/4
example : info p q (1/2)=1 ∧ (1/2+(q true-p true)/(mix p q (1/2) true*info p q (1/2)))=3/2 := by
  norm_num [info,mix,p,q,Fintype.sum_bool]
end BinaryObservationCalibratedScoreTest
