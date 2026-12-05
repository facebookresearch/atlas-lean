/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.ChromatographicRetention
import Mathlib.Tactic.NormNum

/-!
# Tests for the chromatographic retention factor
-/

open Domains.Biology.Biochemistry.ChromatographicRetention

/-- A component eluting at `tR = 6` on a column with hold-up time `tM = 2` has retention factor
`k = (6 - 2) / 2 = 2`. -/
example : retentionFactor 2 6 = 2 := by
  norm_num [retentionFactor]

/-- Non-vacuity: at `tM = 2` and `tR = 6`, the amounts `nS = 2` and `nM = 1` are in the ratio
`k = 2`, and the theorem gives the retardation factor `R = 1 / 3 = tM / tR` with
`k = (1 - R) / R`. -/
example : (1 : ℝ) / 3 = 2 / 6 ∧ retentionFactor 2 6 = (1 - 1 / 3) / (1 / 3) := by
  obtain ⟨-, -, -, h⟩ := retentionFactor_spec (tM := 2) (tR := 6) (by norm_num) (by norm_num)
  obtain ⟨hk, -, hR, -⟩ := h 2 1 (1 / 3) (by norm_num) (by norm_num [retentionFactor])
    (by norm_num)
  exact ⟨hR, hk⟩

/-- An unretained component, `tR = tM = 2`, has `k = 0` and is not retained; with no amount in
the stationary phase (`nS = 0`, `nM = 5`) its retardation factor is `R = 1 = 1 / (1 + k)`. -/
example : retentionFactor 2 2 = 0 ∧ (5 : ℝ) / (0 + 5) = 1 / (1 + retentionFactor 2 2) ∧
    ¬ 0 < retentionFactor 2 2 := by
  obtain ⟨-, -, hpos, h⟩ := retentionFactor_spec (tM := 2) (tR := 2) (by norm_num) le_rfl
  obtain ⟨-, hR, -⟩ := h 0 5 (5 / (0 + 5)) (by norm_num) (by norm_num [retentionFactor]) rfl
  exact ⟨by norm_num [retentionFactor], hR, fun hk ↦ lt_irrefl _ (hpos.1 hk)⟩

/-- The ratio hypothesis is needed: at `tM = 2` and `tR = 6`, amounts `nS = nM = 1`, in the
ratio `1 ≠ k = 2`, put half of the component in the mobile phase, and `1 / 2 ≠ tM / tR`. -/
example : (1 : ℝ) / (1 + 1) ≠ 2 / 6 ∧ (1 : ℝ) / 1 ≠ retentionFactor 2 6 := by
  norm_num [retentionFactor]
