/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LastVertexCutGain
import Mathlib.Tactic

/-! # Expected improvement from a last cut decision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan analyzes a uniformly random cut. Optimizing one final incident cut and classifying when the gain reaches its lower bound are derived here, rather than a deterministic boundary elimination. -/

open MathlibExt.Combinatorics.LastVertexCutGain
namespace LastVertexCutGainTest
-- A distinguished edge of weight 2 dominates remaining imbalance 1 but not 3.
example : gain 2 1=1 ∧ gain 2 3=3/2 := by norm_num [gain]
end LastVertexCutGainTest
