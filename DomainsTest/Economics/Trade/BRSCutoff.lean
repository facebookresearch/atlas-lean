/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.BRSCutoff
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the free-entry cutoff
-/

open MeasureTheory Set Real Domains.Economics.Trade.BRSCutoff

-- The zero-profit normalization at `σ = 3`, `w = 2`, `f = 1`, `r* = 6`, `φ = 2`, `c = 1`:
-- profit `6·2²/3 − 2 = 6 = 2·1·(2² − 1)`.
example : (6 : ℝ) * (2 / 1) ^ ((3 : ℝ) - 1) / 3 - 2 * 1 = 2 * 1 * ((2 / 1) ^ ((3 : ℝ) - 1) - 1) :=
  profit_eq (by norm_num) 2 1

-- A point mass at productivity `2` with `σ = 3`: for `c = 1` the entry value is
-- `(f/δ)((2/1)² − 1) = 3 f/δ`, and for `c = 3` (above the mass) it is `0`.
example : entryValue (Measure.dirac (2 : ℝ)) 1 1 3 1 = 3 := by
  unfold entryValue
  simp only [setIntegral_dirac, mem_Ioi]
  norm_num

example : entryValue (Measure.dirac (2 : ℝ)) 1 1 3 3 = 0 := by
  unfold entryValue
  simp only [setIntegral_dirac, mem_Ioi]
  norm_num

-- The integrability hypothesis holds for the point mass.
private theorem dirac_int : IntegrableOn (fun φ : ℝ => φ ^ ((3 : ℝ) - 1)) (Ioi 0)
    (Measure.dirac (2 : ℝ)) :=
  (integrable_dirac (by simp)).integrableOn

-- Strict decrease: the entry value at `c = 3/2` is below its value `3` at `c = 1`.
example : entryValue (Measure.dirac (2 : ℝ)) 1 1 3 (3 / 2) <
    entryValue (Measure.dirac (2 : ℝ)) 1 1 3 1 := by
  refine entryValue_lt _ one_pos one_pos (by norm_num) dirac_int one_pos (by norm_num) ?_
  unfold entryValue
  simp only [setIntegral_dirac, mem_Ioi]
  norm_num

-- Uniqueness: `c = 1` is the only positive solution of `entryValue = 3`.
example {c : ℝ} (hc : 0 < c) (h : entryValue (Measure.dirac (2 : ℝ)) 1 1 3 c = 3) : c = 1 := by
  have e₁ : entryValue (Measure.dirac (2 : ℝ)) 1 1 3 1 = 3 := by
    unfold entryValue
    simp only [setIntegral_dirac, mem_Ioi]
    norm_num
  exact cutoff_unique _ one_pos one_pos (by norm_num) (by norm_num) dirac_int hc one_pos h e₁

-- Free entry with a wage `w = 5` is the same condition as `entryValue = f_e`.
example (fe c : ℝ) :
    1 / 1 * ∫ φ in Ioi c, 5 * 1 * ((φ / c) ^ ((3 : ℝ) - 1) - 1) ∂(Measure.dirac (2 : ℝ)) = 5 * fe ↔
      entryValue (Measure.dirac (2 : ℝ)) 1 1 3 c = fe :=
  freeEntry_iff _ (by norm_num) 1 1 3 fe c
