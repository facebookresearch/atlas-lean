/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReturnBridgeNormalization
import Mathlib.Tactic

/-! # Two-step return odds and local normalization

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan analyzes sequences of states in a walk. The test comparing local and whole-path normalization is local. -/

namespace ReturnBridgeNormalizationTest
open MathlibExt.Probability.ReturnBridgeNormalization

example : mass (fun (i j : Bool) ↦ if i = j then 0 else if i then 3 else 2)
    false [true,false,true] = 12 := by norm_num [mass]

end ReturnBridgeNormalizationTest
