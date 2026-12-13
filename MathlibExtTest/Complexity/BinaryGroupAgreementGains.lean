/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryGroupAgreementGains
import Mathlib.Tactic

-- Unnormalised all-agree ticket counts: use the complete fine and coarse
-- histograms, not the sums and products in the inverse. Both rosters
-- have 15 tickets, so their normalizing factor is the same at every size.
example :
    let gain := fun (a b c d n : ℕ) => (a+b)^n+(c+d)^n-(a^n+b^n+c^n+d^n)
    gain 1 7 2 5 2=gain 1 8 3 3 2 ∧ gain 1 7 2 5 3=gain 1 8 3 3 3 ∧
      gain 1 7 2 5 4≠gain 1 8 3 3 4 := by decide
