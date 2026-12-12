/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.CommonEndpointExtrema
import Mathlib.Tactic.NormNum

/-! # Missing extrema, an attained nonzero limit, and a constant function -/

open Real Set Filter Topology

namespace CommonEndpointExtremaTest

local notation "U" => Ioo (0 : ℝ) 1

private noncomputable def cap (x : ℝ) := x * (1 - x)

private theorem cap_cont : Continuous cap := by unfold cap; fun_prop
private theorem cap_pos {x : ℝ} (hx : x ∈ U) : 0 < cap x := mul_pos hx.1 (sub_pos.mpr hx.2)
private theorem cap_left : Tendsto cap (𝓝[>] 0) (𝓝 0) := by
  simpa [cap] using (cap_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
private theorem cap_right : Tendsto cap (𝓝[<] 1) (𝓝 0) := by
  simpa [cap] using (cap_cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))

-- The source's alternative cannot be strengthened to both extrema for the positive parabola.
example : (∃ x ∈ U, IsMaxOn cap U x) ∧ ¬ ∃ x ∈ U, IsMinOn cap U x := by
  have nh : ¬ ∃ x ∈ U, IsMinOn cap U x := by
    intro hm
    obtain ⟨x, hx, hle⟩ := (extrema_Ioo_common_endpoint_iff zero_lt_one cap_cont.continuousOn
      cap_left cap_right).1.mp hm
    exact (cap_pos hx).not_ge hle
  have h := exists_extremum_Ioo_zero_endpoint_limits cap_cont.continuousOn cap_left cap_right
  exact ⟨h.resolve_left nh, nh⟩

-- Negating the parabola realizes the other alternative.
example : (∃ x ∈ U, IsMinOn (-cap) U x) ∧ ¬ ∃ x ∈ U, IsMaxOn (-cap) U x := by
  have h := extrema_Ioo_common_endpoint_iff (f := fun x ↦ -cap x) zero_lt_one
    (cap_cont.neg.continuousOn) (by simpa using cap_left.neg) (by simpa using cap_right.neg)
  have hx : (1 / 2 : ℝ) ∈ U := by constructor <;> norm_num
  refine ⟨h.1.mpr ⟨_, hx, neg_nonpos.mpr (cap_pos hx).le⟩, ?_⟩
  rintro hm
  obtain ⟨x, hx, hle⟩ := h.2.mp hm
  exact (neg_lt_zero.mpr (cap_pos hx)).not_ge hle

-- Zero is missing from the image, but it lies in the closure; the image is not compact.
example : (0 : ℝ) ∈ closure (cap '' U) ∧ ¬IsCompact (cap '' U) := by
  obtain ⟨hcl, hc⟩ := image_Ioo_common_endpoint_closure_and_compactness zero_lt_one
    cap_cont.continuousOn cap_left cap_right
  refine ⟨hcl ▸ mem_insert _ _, fun h ↦ ?_⟩
  obtain ⟨x, hx, he⟩ := hc.mp h
  exact (cap_pos hx).ne' he

-- A nonconstant function may hit its common limit in the interior and have compact image.
example : IsCompact ((fun x : ℝ ↦ 5 + cap x * (x - 1 / 2)) '' U) := by
  let f (x : ℝ) := 5 + cap x * (x - 1 / 2)
  have hf : Continuous f := by dsimp [f, cap]; fun_prop
  have hl : Tendsto f (𝓝[>] 0) (𝓝 5) := by
    simpa [f, cap] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hr : Tendsto f (𝓝[<] 1) (𝓝 5) := by
    simpa [f, cap] using (hf.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  apply (image_Ioo_common_endpoint_closure_and_compactness zero_lt_one hf.continuousOn hl hr).2.mpr
  exact ⟨1 / 2, by constructor <;> norm_num, by simp [f]⟩

-- At equality the same point can witness both tests, including for a constant function.
example : (∃ x ∈ U, IsMinOn (fun _ : ℝ ↦ (7 : ℝ)) U x) ∧
    ∃ x ∈ U, IsMaxOn (fun _ : ℝ ↦ (7 : ℝ)) U x := by
  have he := extrema_Ioo_common_endpoint_iff (f := fun _ ↦ (7 : ℝ)) zero_lt_one
    continuousOn_const tendsto_const_nhds tendsto_const_nhds
  have hx : (1 / 2 : ℝ) ∈ U := by constructor <;> norm_num
  exact ⟨he.1.mpr ⟨_, hx, le_rfl⟩, he.2.mpr ⟨_, hx, le_rfl⟩⟩

end CommonEndpointExtremaTest
