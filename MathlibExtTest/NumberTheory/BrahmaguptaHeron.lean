/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BrahmaguptaHeron
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory

-- Hone’s ordered sides (15,13,14) have the displayed parameters (3,4,6).
example : 0 < (15 : ℚ) ∧ 0 < (13 : ℚ) ∧ 0 < (14 : ℚ) ∧ 0 < (84 : ℚ) ∧
    (16 : ℚ) * 84^2 = (15+13+14) * (-15+13+14) * (15-13+14) * (15+13-14) := by
  apply (brahmagupta_heron_iff 15 13 14 84).2
  exact ⟨3, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

#print axioms brahmagupta_heron_iff
