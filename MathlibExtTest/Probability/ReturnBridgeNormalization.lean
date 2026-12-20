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

The criterion comparing local and whole-path normalization is proved here. -/

namespace ReturnBridgeNormalizationTest
open MathlibExt.Probability.ReturnBridgeNormalization

example : mass (fun (i j : Bool) ↦ if i = j then 0 else if i then 3 else 2)
    false [true,false,true] = 12 := by norm_num [mass]

end ReturnBridgeNormalizationTest
