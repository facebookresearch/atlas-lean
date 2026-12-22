/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FastestReplicaScoreBias
import Mathlib.Tactic

/-! # Selection bias among independent timed replicas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions and error reduction, pp. 22–23; §2.3.1, Algorithm 2.24, p. 24. Vadhan uses independent runs for amplification or averaging. Selecting a result solely by completion time can change its distribution; the resulting score identity is derived here. -/

open MathlibExt.Probability.FastestReplicaScoreBias Finset
namespace FastestReplicaScoreBiasTest
-- Fast and slow completions each occur half the time, with scores zero and four.
-- Taking the fastest of two drops the expected score from two to one.
private noncomputable def s (i : ℕ) : ℝ := if i=0 then 1 else if i=1 then 1/2 else 0
private def z (i : ℕ) : ℝ := if i=0 then 0 else 4
example : mean 1 1 s z=2 ∧ mean 1 2 s z=1 := by norm_num [mean,s,z,sum_range_succ]
end FastestReplicaScoreBiasTest
