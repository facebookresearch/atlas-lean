/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StoppedCoinMeanReciprocalBias
import Mathlib.Tactic

/-! # A reciprocal-duration diagnostic for stopped sample means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions and their average, pp. 22–23; §3.4, binary computation trees, pp. 59–60. Vadhan discusses averages of repeated trials and binary computation trees. The terminal-polynomial bias diagnostic and unbiasedness criterion are proved here. -/

open MathlibExt.Probability.StoppedCoinMeanReciprocalBias
namespace StoppedCoinMeanReciprocalBiasTest
-- The two one-draw histories give back the target bias exactly.
example : weight 1 1 0+weight 1 0 1=(1 : Polynomial ℝ) := by simp [weight]
-- After a zero stop at three. After a one choose two or six with equal chances.
-- Reciprocal duration is constant across the two branches, but mean duration is not.
example (p : ℝ) : (1-p)*(2*p/3)+p*((1+p)/2+(1+5*p)/6)/2=p ∧
    (1-p)*3+p*(2+6)/2=3+p := by constructor <;> ring

end StoppedCoinMeanReciprocalBiasTest
