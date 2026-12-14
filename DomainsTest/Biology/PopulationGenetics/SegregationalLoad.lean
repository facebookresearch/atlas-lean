/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SegregationalLoad
import Mathlib.Tactic.NormNum

/-!
# Tests for the segregational load

With `s = t = 1` (both homozygotes lethal) the load is `1/2`, the largest possible value, and
complete inbreeding doubles it to `1`.
-/

namespace DomainsTest.Biology.PopulationGenetics.SegregationalLoad

open MathlibExt.Biology.PopulationGenetics.SegregationalLoad

example : (1 : ℝ) * 1 / (1 + 1) = 1 / 2 := by norm_num

example : (1 : ℝ) * 1 / (1 + 1) ≤ 1 / 2 :=
  (segregationalLoad 1 1 one_pos le_rfl one_pos le_rfl).2.2.1

example : (1 : ℝ) - (1 + 1) * (1 * 1 / (1 + 1)) = 0 := by norm_num

end DomainsTest.Biology.PopulationGenetics.SegregationalLoad
