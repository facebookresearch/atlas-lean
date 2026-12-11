/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NearestFlatSupportThreshold
import Mathlib.Tactic

/-! # Optimal single flat approximation at fixed support size

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9 and Lemma 6.10, p. 173. Vadhan decomposes a capped source into a mixture of flat sources. The nearest individual flat source and the exact equality conditions are derived here. -/

open MathlibExt.Probability.NearestFlatSupportThreshold Finset
namespace NearestFlatSupportThresholdTest
-- Flattening the 3/4,1/4 law on both atoms costs 1/4. Flattening on just the lighter
-- atom costs 3/4 rather than 1/4.
private noncomputable def p (i : Bool) : ℝ := if i then 1/4 else 3/4
example : loss p 2 univ=1/4 ∧ loss p 1 {true}=3/4 := by norm_num [loss,p,Fintype.sum_bool]
end NearestFlatSupportThresholdTest
