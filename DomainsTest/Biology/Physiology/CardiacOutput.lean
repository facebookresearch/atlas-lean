/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.CardiacOutput
import Mathlib.Tactic.NormNum

/-!
# Tests for cardiac output

The page's worked values: at 75 beats/min and 70 mL per beat the output is 5,250 mL/min, that
is 5.25 L/min, and at zero rate the output is zero.
-/

namespace DomainsTest.Biology.Physiology.CardiacOutput

open MathlibExt.Biology.Physiology.CardiacOutput

example : cardiacOutput 75 70 = 5250 := by
  norm_num [cardiacOutput]

example : cardiacOutput 75 70 / 1000 = 5.25 := by
  norm_num [cardiacOutput]

example (s : ℝ) : cardiacOutput 0 s = 0 := by
  simp [cardiacOutput]

end DomainsTest.Biology.Physiology.CardiacOutput
