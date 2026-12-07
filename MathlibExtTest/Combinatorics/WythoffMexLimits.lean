/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffMexLimits
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Topology goldenRatio

namespace MetaMathlibExt.WythoffMexLimitsTest

-- The zero index is outside the positive tail used by the limit proof.
example (ℓ : ℕ) : (wythoffMexA ℓ 0 : ℝ) / (0 : ℕ) = 0 ∧
    (wythoffMexB ℓ 0 : ℝ) / (0 : ℕ) = 0 := by simp

-- The two limits together force the ratio of companion to first sequence to converge to
-- φ, not to 1 or φ². This uses the relative order and nonzero value of the slopes.
example : Tendsto (fun n : ℕ => (wythoffMexB 1 n : ℝ) / wythoffMexA 1 n) atTop (𝓝 φ) := by
  obtain ⟨ha, hb⟩ := wythoffMex_tendsto_goldenRatio 1 (by decide)
  have h := hb.div ha Real.goldenRatio_pos.ne'
  have hφ : φ ^ 2 / φ = φ := by rw [sq, mul_div_cancel_right₀ _ Real.goldenRatio_pos.ne']
  rw [hφ] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  exact div_div_div_cancel_right₀ hn' _ _

end MetaMathlibExt.WythoffMexLimitsTest
