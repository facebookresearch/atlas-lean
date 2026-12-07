/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.QuasispeciesStalling
import Mathlib.Tactic.NormNum

/-! # Tests for the error threshold with stalling after mismatches

* `HasPositiveMasterState r 1 a` holds for all `r` and `a`.
* With `r = 2` and `a = 1`, so `a / (r (a + 1) - 1) = 1/3`, `HasPositiveMasterState 2 (1/2) 1`
  holds and `HasPositiveMasterState 2 (1/4) 1` does not.
* With `r = 2`, `μ = 1/2` and `S = 2`, so `a = 1`, `HasPositiveMasterState` holds at
  `q = (1 - μ) ^ 1` and fails at `q = (1 - μ) ^ 2`.
* Negative witness: at `μ = 2`, `r = 2` and `S = 1`,
  `log (r + μ S (r - 1)) / μ ≤ log (r + S (r - 1)) / μ` fails, so that bound can fail for
  `μ > 1`.
-/

namespace DomainsTest.Biology.Dynamics.QuasispeciesStalling

open Real
open Domains.Biology.Dynamics.QuasispeciesStalling

example (r a : ℝ) : HasPositiveMasterState r 1 a :=
  ⟨1, 0, 0, one_pos, le_rfl, le_rfl, by ring, by ring, by ring, by ring⟩

-- At `r = 2`, `a = 1`: `a / (r (a + 1) - 1) = 1/3`.
example : HasPositiveMasterState 2 (1 / 2) 1 ∧ ¬ HasPositiveMasterState 2 (1 / 4) 1 := by
  have h := (errorThreshold_stalling (r := 2) (μ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).2.1 1
  refine ⟨(h (1 / 2) one_pos (by norm_num) (by norm_num)).2 (by norm_num), fun h' => ?_⟩
  have := (h (1 / 4) one_pos (by norm_num) (by norm_num)).1 h'
  norm_num at this

-- At `r = 2`, `μ = 1/2`, `S = 2` the theorem reduces both parts to `1 < log 3 / log 2 < 2`.
example : HasPositiveMasterState 2 ((1 - 1 / 2) ^ 1) (1 / 2 * 2)⁻¹ ∧
    ¬ HasPositiveMasterState 2 ((1 - 1 / 2) ^ 2) (1 / 2 * 2)⁻¹ := by
  have h := (errorThreshold_stalling (r := 2) (μ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 2 (by norm_num)
  have h2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have h23 : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have h34 : log 3 < log (2 ^ 2) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow] at h34
  have hneg : -log (1 - 1 / 2 : ℝ) = log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv, neg_neg]
  have h3 : (2 : ℝ) + 1 / 2 * 2 * (2 - 1) = 3 := by norm_num
  refine ⟨(h 1).2 ?_, fun h' => ?_⟩
  · rw [hneg, h3, lt_div_iff₀ h2]
    simpa using h23
  · have := (h 2).1 h'
    rw [hneg, h3, lt_div_iff₀ h2] at this
    linarith

-- Negative witness: at `μ = 2` the bound would say `log 4 / 2 ≤ log 3 / 2`.
example : ¬ (log (2 + 2 * 1 * (2 - 1)) / 2 ≤ log (2 + 1 * (2 - 1)) / (2 : ℝ)) := by
  have h34 : log 3 < log 4 := log_lt_log (by norm_num) (by norm_num)
  norm_num
  linarith

end DomainsTest.Biology.Dynamics.QuasispeciesStalling
