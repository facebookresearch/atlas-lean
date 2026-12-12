/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Bounds.Image
import
  MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsArithmeticalCompactSetDerivedSetIterate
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

-- For module 2 and ratio 3, check the initial block of layer 1 independently.
-- The first point of each layer is its greatest point, and scaling preserves greatest points.
example (hK₂ : IsSelfSimilarCompactSet K 2 3) :
    Tendsto (fun n : ℕ => t 1 n) atTop (𝓝 (t 0 0 / 3)) := by
  have h0 : (0 : Ordinal.{0}) < ω ^ ω := opow_pos _ omega0_pos
  have hmax (u : ℕ) : IsGreatest (selfSimilarLayer K u) (t u 0) := by
    rw [← htK u]
    refine ⟨Set.mem_image_of_mem _ h0, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (ht u).antitoneOn h0 ha zero_le
  have hscale : (fun x : ℝ => 3 * x) '' selfSimilarLayer K 2 = selfSimilarLayer K 0 := by
    simpa only [pow_one, one_mul, zero_add] using hK₂.layer_image_mul_pow 0 1
  have hmono : Monotone (fun x : ℝ => 3 * x) := fun _ _ h =>
    mul_le_mul_of_nonneg_left h (by norm_num)
  have hscaled : IsGreatest (selfSimilarLayer K 0) (3 * t 2 0) :=
    hscale ▸ hmono.map_isGreatest (hmax 2)
  have hend : t 2 0 = t 0 0 / 3 := by
    have heq := hscaled.unique (hmax 0)
    linarith
  simpa only [mul_zero, zero_add, hend] using
    isSelfSimilarCompactSet_layer_enum_tendsto hK₂ ht htK 1 h0

-- A client applies the last-layer theorem at the nonzero block index `1`.
example : Tendsto (fun n : ℕ => t (μ - 1) (ω + n)) atTop (𝓝 (t 0 1 / ρ)) := by
  have h1 : (1 : Ordinal.{0}) < ω ^ ω := by
    calc
      (1 : Ordinal.{0}) < ω := one_lt_omega0
      _ = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
      _ ≤ ω ^ ω := opow_le_opow_right omega0_pos one_lt_omega0.le
  simpa only [mul_one] using isSelfSimilarCompactSet_layer_enum_tendsto_last hK ht htK h1

end MetaMathlibExt.isSelfSimilarCompactSet_layer_enum_tendsto
