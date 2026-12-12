/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CancerGenomics.RegularInteriorDosing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for regular interior dosing arcs

Apply `Domains.Biology.CancerGenomics.RegularInteriorDosing.regular_interior_dosing_arcs`
to varying doses: chemotherapy with weight `1`, bound `2`, potential `-(1 + t)²`
on `(0, 1)`, and immunotherapy with weight `2`, bound `3`, potential `-2 (1 + t)²`
on `(1, 2)`. Both doses equal time and remain strictly interior. The resulting
corollary checks stationarity and the strict Legendre condition throughout both
nonempty intervals.
-/

namespace DomainsTest.Biology.CancerGenomics.RegularInteriorDosing

open Domains.Biology.CancerGenomics.ThreeRegimeDosing

example :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (channelObjective 1 (-(1 + t) ^ 2)) 0 t ∧
      0 < deriv (deriv (channelObjective 1 (-(1 + t) ^ 2))) t) ∧
    (∀ t ∈ Set.Ioo (1 : ℝ) 2,
      HasDerivAt (channelObjective 2 (-2 * (1 + t) ^ 2)) 0 t ∧
      0 < deriv (deriv (channelObjective 2 (-2 * (1 + t) ^ 2))) t) := by
  have hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      IsMinOn (channelObjective 1 (-(1 + t) ^ 2)) (Set.Icc 0 2) t ∧
      t ∈ Set.Ioo 0 2 := by
    intro t ht
    have hi : t ∈ Set.Ioo (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
    have heq : t = Real.saturatingArgmin 1 (-(1 + t) ^ 2) 2 := by
      rw [Real.saturatingArgmin_of_lt_of_lt
        (by nlinarith [mul_self_lt_mul_self ht.1.le ht.2]) (by nlinarith [ht.1])]
      simp only [neg_neg, div_one, Real.sqrt_sq (by linarith [ht.1] : 0 ≤ 1 + t)]
      ring
    have hmin := (Real.isMinOn_saturating_iff (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 2) ⟨hi.1.le, hi.2.le⟩).mpr heq
    have hf : channelObjective 1 (-(1 + t) ^ 2) =
        fun w ↦ 1 * w + (-(1 + t) ^ 2) * (w / (1 + w)) := by
      funext w
      simp only [channelObjective, mul_div_assoc]
    exact ⟨hf ▸ hmin, hi⟩
  have hv : ∀ t ∈ Set.Ioo (1 : ℝ) 2,
      IsMinOn (channelObjective 2 (-2 * (1 + t) ^ 2)) (Set.Icc 0 3) t ∧
      t ∈ Set.Ioo 0 3 := by
    intro t ht
    have hi : t ∈ Set.Ioo (0 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq : t = Real.saturatingArgmin 2 (-2 * (1 + t) ^ 2) 3 := by
      rw [Real.saturatingArgmin_of_lt_of_lt
        (by nlinarith [mul_self_lt_mul_self hi.1.le ht.2]) (by nlinarith [ht.1])]
      have hquot : -(-2 * (1 + t) ^ 2) / 2 = (1 + t) ^ 2 := by ring
      rw [hquot, Real.sqrt_sq (by linarith [ht.1] : 0 ≤ 1 + t)]
      ring
    have hmin := (Real.isMinOn_saturating_iff (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 3) ⟨hi.1.le, hi.2.le⟩).mpr heq
    have hf : channelObjective 2 (-2 * (1 + t) ^ 2) =
        fun w ↦ 2 * w + (-2 * (1 + t) ^ 2) * (w / (1 + w)) := by
      funext w
      simp only [channelObjective, mul_div_assoc]
    exact ⟨hf ▸ hmin, hi⟩
  have hΦu : ContinuousOn (fun t : ℝ ↦ -(1 + t) ^ 2) (Set.Ioo 0 1) :=
    ((continuous_const.add continuous_id).pow 2).neg.continuousOn
  have hΦv : ContinuousOn (fun t : ℝ ↦ -2 * (1 + t) ^ 2) (Set.Ioo 1 2) :=
    (continuous_const.mul ((continuous_const.add continuous_id).pow 2)).continuousOn
  have h := Domains.Biology.CancerGenomics.RegularInteriorDosing.regular_interior_dosing_arcs
    1 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ↦ -(1 + t) ^ 2) (fun t ↦ -2 * (1 + t) ^ 2) (fun t ↦ t) (fun t ↦ t)
    0 1 1 2 hu hv hΦu hΦv
  exact ⟨fun t ht ↦ (h.1 t ht).2.2, fun t ht ↦ (h.2.1 t ht).2.2⟩

end DomainsTest.Biology.CancerGenomics.RegularInteriorDosing
