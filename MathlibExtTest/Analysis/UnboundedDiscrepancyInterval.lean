/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.UnboundedDiscrepancyInterval

/-!
# A test for interval discrepancy

The sequence alternating between the endpoints has a fixed interval witnessing discrepancies
larger than every natural number, not merely a different interval for each bound.
-/

open MathlibExt.Analysis.UnboundedDiscrepancyIntervalErdosProblem255Wanted

example : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ k : ℕ, ∃ N : ℕ,
    (k : ℝ) < |discrepancy (fun n => if Even n then 0 else 1) a b N| := by
  let z (n : ℕ) : ℝ := if Even n then 0 else 1
  have hz (n : ℕ) : z n ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : Even n <;> simp [z, h]
  obtain ⟨a, b, ha, hab, hb, h⟩ := unboundedDiscrepancyInterval_holds z hz
  exact ⟨a, b, ha, hab, hb, fun k => h k⟩
