/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Examples of tailoring and chopping a revenue curve

The curve `kink q = min (1 + q) (4 (1 - q))` takes the value `1` at `0`, peaks at its monopoly
quantile `3/5` with value `8/5`, and vanishes at `1`.

* Chopping at `3/5` gives `0` at `0`, `3/10` at `4/5`, and moves the value `1` at `0` to another
  curve without changing the sum.
* Tailoring at `1/5` replaces the curve after `1/5` by the chord `(3/2)(1 - q)`, which lies strictly
  below `kink` at `3/5`. At price `2` the quantile `1/2` sells under `kink` but not after tailoring.
  At price `3` the quantile `1/2` sells under `kink` with equality, since a tie sells.
* Control: `kink` is not nondecreasing on `[0, 4/5]`. Chopping there leaves `-1/5` at `1` rather
  than the endpoint `0` that `chop_eq_of_ge` gives under that hypothesis. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- A concave curve with value `1` at `0` and monopoly quantile `3/5`. -/
noncomputable def kink (q : ℝ) : ℝ := min (1 + q) (4 * (1 - q))

lemma kink_concave : ConcaveOn ℝ (Icc 0 1) kink := by
  refine ConcaveOn.inf ?_ ?_ <;> refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩ <;>
    simp only [smul_eq_mul] <;> (have : b = 1 - a := by linarith) <;> subst this <;> ring

lemma kink_eq_of_le {q : ℝ} (hq : q ≤ 3 / 5) : kink q = 1 + q := by
  unfold kink
  exact min_eq_left (by linarith)

lemma kink_zero : kink 0 = 1 := by
  rw [kink_eq_of_le (q := 0) (by norm_num)]
  norm_num

lemma kink_one : kink 1 = 0 := by
  unfold kink
  rw [min_eq_right (show (4 : ℝ) * (1 - 1) ≤ 1 + 1 by norm_num)]
  norm_num

lemma kink_mono : MonotoneOn kink (Icc 0 (3 / 5)) := by
  intro x hx y hy hxy
  rw [kink_eq_of_le hx.2, kink_eq_of_le hy.2]
  linarith

/-! ### Chopping at the monopoly quantile -/

example : chop kink (3 / 5) 0 = 0 :=
  chop_zero kink_concave (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1) kink_mono

example : chop kink (3 / 5) (4 / 5) = 3 / 10 := by
  rw [chop_eq_of_ge kink_concave (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)
      kink_mono (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) ≤ 1),
    kink_eq_of_le (q := 3 / 5) (by norm_num), kink_zero]
  norm_num

-- The value `kink 0 = 1` moves to the curve `(1/2)(1 - q)`; the sum at `0` stays `3/2`.
example : chop kink (3 / 5) 0 + addTail (fun q => 1 / 2 * (1 - q)) (kink 0) 0 = 3 / 2 := by
  rw [chop_zero_add_addTail_zero kink_concave (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by norm_num : (3 / 5 : ℝ) < 1) kink_mono, kink_zero]
  norm_num

/-! ### Tailoring below the monopoly quantile -/

example : tailor kink (1 / 5) (3 / 5) = 3 / 5 := by
  rw [tailor_eq_of_ge kink_concave (le_of_eq kink_one.symm) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (1 / 5 : ℝ) < 1) (by norm_num : (1 / 5 : ℝ) ≤ 3 / 5)
    (by norm_num : (3 / 5 : ℝ) ≤ 1), chord, kink_eq_of_le (q := 1 / 5) (by norm_num)]
  norm_num

example : tailor kink (1 / 5) (3 / 5) < kink (3 / 5) := by
  have h : tailor kink (1 / 5) (3 / 5) ≤ chord kink (1 / 5) (3 / 5) := min_le_right _ _
  rw [chord, kink_eq_of_le (q := 1 / 5) (by norm_num)] at h
  rw [kink_eq_of_le (q := 3 / 5) (by norm_num)]
  norm_num at h ⊢
  linarith

-- At price `2` the quantile `1/2` sells under `kink`.
example : (1 / 2 : ℝ) ∈ sellSet kink 2 :=
  ⟨⟨by norm_num, by norm_num⟩, by rw [kink_eq_of_le (q := 1 / 2) (by norm_num)]; norm_num⟩

-- After tailoring at `1/5` it does not: the chord gives `3/4 < 1`.
example : (1 / 2 : ℝ) ∉ sellSet (tailor kink (1 / 5)) 2 := by
  intro h
  have h2 : 2 * (1 / 2 : ℝ) ≤ chord kink (1 / 5) (1 / 2) := h.2.trans (min_le_right _ _)
  rw [chord, kink_eq_of_le (q := 1 / 5) (by norm_num)] at h2
  norm_num at h2

-- A tie sells: at price `3`, `3 · (1/2) = kink (1/2)`.
example : (1 / 2 : ℝ) ∈ sellSet kink 3 :=
  ⟨⟨by norm_num, by norm_num⟩, by rw [kink_eq_of_le (q := 1 / 2) (by norm_num)]; norm_num⟩

/-! ### Control: chopping past the monopoly quantile -/

-- `kink` decreases on `[3/5, 4/5]`, so `MonotoneOn kink (Icc 0 (4/5))` fails, and the chopped
-- curve ends at `-1/5` instead of `0`.
example : ¬ MonotoneOn kink (Icc 0 (4 / 5)) := by
  intro h
  have h' := h (⟨by norm_num, by norm_num⟩ : (3 / 5 : ℝ) ∈ Icc 0 (4 / 5))
    (⟨by norm_num, le_rfl⟩ : (4 / 5 : ℝ) ∈ Icc 0 (4 / 5)) (by norm_num)
  have hk : kink (4 / 5) = 4 / 5 := by
    unfold kink
    rw [min_eq_right (show (4 : ℝ) * (1 - 4 / 5) ≤ 1 + 4 / 5 by norm_num)]
    norm_num
  rw [kink_eq_of_le (q := 3 / 5) (by norm_num), hk] at h'
  norm_num at h'

example : chop kink (4 / 5) 1 = -1 / 5 := by
  have hk : kink (4 / 5) = 4 / 5 := by
    unfold kink
    rw [min_eq_right (show (4 : ℝ) * (1 - 4 / 5) ≤ 1 + 4 / 5 by norm_num)]
    norm_num
  have hm : min (1 : ℝ) (4 / 5) = 4 / 5 := min_eq_right (by norm_num)
  simp only [chop, tailor, chord, flatAfter, hm, hk, kink_zero, sub_self, mul_zero, zero_div]
  rw [min_eq_left (show (4 / 5 : ℝ) - 1 ≤ 0 by norm_num)]
  norm_num

/-! ### A selling supremum that does not sell -/

private noncomputable def endpointDrop (q : ℝ) : ℝ := if q < 1 then 2 else 1

private lemma endpointDrop_concave : ConcaveOn ℝ (Icc 0 1) endpointDrop := by
  refine concaveOn_iff_pairwise_pos.2 ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  have hlt : a * x + b * y < a * 1 + b * 1 := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h.trans_le hy.2) ha)
        (mul_le_mul_of_nonneg_left hy.2 hb.le)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 ha.le)
        (mul_lt_mul_of_pos_left (h.trans_le hx.2) hb)
  have hz : a * x + b * y < 1 := by simpa [hab] using hlt
  have bound (u : ℝ) : endpointDrop u ≤ 2 := by unfold endpointDrop; split <;> norm_num
  rw [show endpointDrop (a * x + b * y) = 2 from ite_eq_left hz]
  calc a * endpointDrop x + b * endpointDrop y ≤ a * 2 + b * 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (bound x) ha.le)
          (mul_le_mul_of_nonneg_left (bound y) hb.le)
    _ = 2 := by linarith

private lemma endpointDrop_sellSet : sellSet endpointDrop (3 / 2) = Ico 0 1 := by
  ext q
  constructor
  · rintro ⟨hq, hp⟩
    refine ⟨hq.1, lt_of_le_of_ne hq.2 ?_⟩
    rintro rfl
    norm_num [endpointDrop] at hp
  · intro hq
    refine ⟨⟨hq.1, hq.2.le⟩, ?_⟩
    change 3 / 2 * q ≤ (if q < 1 then (2 : ℝ) else 1)
    rw [ite_eq_left hq.2]
    linarith [hq.2]

/-- At price `3/2`, all quantiles in `[0, 1)` sell, but the supremum `1` does not. -/
example : sellQuantile endpointDrop (3 / 2) = 1 ∧
    sellQuantile endpointDrop (3 / 2) ∉ sellSet endpointDrop (3 / 2) := by
  rw [sellQuantile, endpointDrop_sellSet, csSup_Ico (zero_lt_one : (0 : ℝ) < 1)]
  simp

/-- The comparison applies to this discontinuous concave curve without an attainment premise. -/
example : sellQuantile (tailor endpointDrop (1 / 2)) (3 / 2) ≤ 1 := by
  calc _ ≤ sellQuantile endpointDrop (3 / 2) :=
        tailor_sellQuantile_le endpointDrop_concave (by norm_num [endpointDrop])
          (by norm_num [endpointDrop]) (by norm_num) (by norm_num) _
    _ = 1 := by rw [sellQuantile, endpointDrop_sellSet, csSup_Ico (zero_lt_one : (0 : ℝ) < 1)]

/-- At the degenerate cut the formula is zero even when `r(1)` is nonzero. -/
example : chord (fun _ : ℝ => 2) 1 1 = 0 := by norm_num [chord]

/-- For continuous concave curves, the supremum comparison implies the sale probability bound. -/
example {r : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (p : ℝ) :
    (valueLaw (tailor r a)).real (Ici p) ≤ (valueLaw r).real (Ici p) := by
  have hz : 0 ≤ tailor r a 0 := by rwa [tailor_zero hr h1 ha0 ha1]
  rw [valueLaw_real_Ici (concaveOn_tailor hr a) (continuousOn_tailor hc a) hz p,
    valueLaw_real_Ici hr hc h0 p]
  exact tailor_sellQuantile_le hr h0 h1 ha0 ha1 p
