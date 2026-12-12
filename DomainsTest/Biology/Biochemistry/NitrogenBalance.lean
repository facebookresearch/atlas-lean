/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.NitrogenBalance
import Mathlib.Tactic.NormNum

/-! # Regression checks for nitrogen balance and protein mass conversion -/

open WantedExt.Biology.NitrogenBalanceWanted

example : AtRequirement nitrogen_balance_and_protein_requirement.val.1 1 (-2) 2 1 := by
  apply (nitrogen_balance_and_protein_requirement.property.1 1 (-2) 2 1
    (by norm_num) (by norm_num)).2.1.mpr
  norm_num

example : nitrogen_balance_and_protein_requirement.val.2 104.2 / 1000 = 0.65125 := by
  obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := nitrogen_balance_and_protein_requirement.property
  exact h
