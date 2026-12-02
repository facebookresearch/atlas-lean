/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetLayerEnumTendsto

namespace MetaMathlibExt.isSelfSimilarCompactSet_layer_enum_tendsto

open Ordinal Filter Topology

variable {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ)
  {t : ℕ → Ordinal.{0} → ℝ} (ht : ∀ u, StrictAntiOn (t u) (Set.Iio (ω ^ ω)))
  (htK : ∀ u, t u '' Set.Iio (ω ^ ω) = selfSimilarLayer K u)

-- At the first index, the block is the whole initial segment of naturals.
example (u : ℕ) : Tendsto (fun n : ℕ => t u n) atTop (𝓝 (t (u + 1) 0)) := by
  have h0 : (0 : Ordinal.{0}) < ω ^ ω := by
    calc (0 : Ordinal.{0}) < ω := omega0_pos
      _ ≤ ω ^ ω := by
        calc ω = ω ^ (1 : Ordinal) := (opow_one _).symm
          _ ≤ ω ^ ω := opow_le_opow_right omega0_pos one_lt_omega0.le
  simpa using isSelfSimilarCompactSet_layer_enum_tendsto hK ht htK u h0

-- The statement itself, applied at a general index.
example (u : ℕ) {α : Ordinal.{0}} (hα : α < ω ^ ω) :
    Tendsto (fun n : ℕ => t u (ω * α + n)) atTop (𝓝 (t (u + 1) α)) :=
  isSelfSimilarCompactSet_layer_enum_tendsto hK ht htK u hα

-- At the first infinite index, the block starts at `ω ^ 2`.
example (u : ℕ) (hω : (ω : Ordinal.{0}) < ω ^ ω) :
    Tendsto (fun n : ℕ => t u ((ω : Ordinal.{0}) * ω + n)) atTop
      (𝓝 (t (u + 1) (ω : Ordinal.{0}))) :=
  isSelfSimilarCompactSet_layer_enum_tendsto hK ht htK u hω

-- A concrete decreasing block with ratio 3 and unscaled endpoint 6.
-- Its first term is 7/3, whereas its limit is 2, not 6 or 18.
example : StrictAnti (fun n : ℕ => ((6 : ℝ) + 1 / ((n : ℝ) + 1)) / 3) ∧
    ((6 : ℝ) + 1 / ((0 : ℝ) + 1)) / 3 = 7 / 3 ∧
    Tendsto (fun n : ℕ => ((6 : ℝ) + 1 / ((n : ℝ) + 1)) / 3) atTop (𝓝 ((6 : ℝ) / 3)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro m n hmn
    have hcast : (m : ℝ) < n := by exact_mod_cast hmn
    have hrecip : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  · simpa only [add_zero] using
      ((tendsto_const_nhds (x := (6 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const 3

-- A client applies the last-layer theorem at the nonzero block index `1`.
example : Tendsto (fun n : ℕ => t (μ - 1) (ω + n)) atTop (𝓝 (t 0 1 / ρ)) := by
  have h1 : (1 : Ordinal.{0}) < ω ^ ω := by
    calc
      (1 : Ordinal.{0}) < ω := one_lt_omega0
      _ = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
      _ ≤ ω ^ ω := opow_le_opow_right omega0_pos one_lt_omega0.le
  simpa only [mul_one] using isSelfSimilarCompactSet_layer_enum_tendsto_last hK ht htK h1

end MetaMathlibExt.isSelfSimilarCompactSet_layer_enum_tendsto
