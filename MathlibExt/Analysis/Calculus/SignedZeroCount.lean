/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.Linarith

/-! # The signed number of simple zeros on a real interval -/

public section

open Set Filter SignType
open scoped Topology

namespace Real

private lemma crossing_signs {f : ℝ → ℝ} {x : ℝ} (hz : f x = 0) (hd : deriv f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, (y < x → (if 0 < deriv f x then f y < 0 else 0 < f y)) ∧
      (x < y → (if 0 < deriv f x then 0 < f y else f y < 0)) := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg hn hz] with y hy
    simp only [not_lt.mpr hn.le, ↓reduceIte]
    exact ⟨fun h => sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr h))),
      fun h => sign_eq_neg_one_iff.mp (hy.trans (sign_neg (sub_neg.mpr h)))⟩
  · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos hp hz] with y hy
    simp only [hp, ↓reduceIte]
    exact ⟨fun h => sign_eq_neg_one_iff.mp (hy.trans (sign_neg (sub_neg.mpr h))),
      fun h => sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr h)))⟩

private lemma finite_simple_zeros {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Icc a b, f x = 0 → deriv f x ≠ 0) : (Icc a b ∩ f ⁻¹' {0}).Finite := by
  apply (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro x ⟨hx, hz⟩
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp (crossing_signs hz (hd x hx hz))
  refine ⟨Metric.ball x δ, Metric.isOpen_ball, ?_⟩
  ext y; constructor
  · rintro ⟨hy, _, he⟩; change f y = 0 at he
    obtain ⟨hl, hr⟩ := hs (Metric.mem_ball.mp hy)
    rcases lt_trichotomy y x with h | h | h
    · specialize hl h; split at hl <;> linarith
    · exact h
    · specialize hr h; split at hr <;> linarith
  · rintro rfl; exact ⟨Metric.mem_ball_self hδ, hx, hz⟩

/-- **The signed count of simple zeros on a real interval.** Let $a\le b$ and let $f$ be real and
continuous on $[a,b]$, nonzero at both endpoints, and differentiable with nonzero derivative at
each zero. The zeros on the interval form a finite set. Count each zero with weight $+1$ if its
derivative is positive and $-1$ if negative. The sum is $\mathbf{1}_{f(b)>0}-\mathbf{1}_{f(a)>0}$.

Source: proved here. -/
theorem exists_finset_signed_zero_count {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (ha : f a ≠ 0) (hb : f b ≠ 0)
    (hd : ∀ x ∈ Icc a b, f x = 0 → deriv f x ≠ 0) :
    ∃ Z : Finset ℝ, (∀ x, x ∈ Z ↔ x ∈ Icc a b ∧ f x = 0) ∧
      ∑ x ∈ Z, (if 0 < deriv f x then (1 : ℤ) else -1) =
        (if 0 < f b then 1 else 0) - (if 0 < f a then 1 else 0) := by
  classical
  let Z := (finite_simple_zeros hc hd).toFinset
  have hZ (x : ℝ) : x ∈ Z ↔ x ∈ Icc a b ∧ f x = 0 := Set.Finite.mem_toFinset _
  let w (x : ℝ) : ℤ := if 0 < deriv f x then 1 else -1
  -- At a zero, give the positive-side indicator its value immediately to the right.
  let q (x : ℝ) : ℤ := if 0 < f x ∨ (f x = 0 ∧ 0 < deriv f x) then 1 else 0
  let J (z x : ℝ) : ℤ := if z ≤ x then w z else 0
  -- Subtract the jumps already crossed. The resulting integer is locally constant.
  let H (x : ℝ) := q x - ∑ z ∈ Z, J z x
  have hstable {x z : ℝ} (hne : z ≠ x) : ∀ᶠ y in 𝓝 x, J z y = J z x := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [eventually_gt_nhds h] with y hy; simp [J, h.le, hy.le]
    · filter_upwards [eventually_lt_nhds h] with y hy; simp [J, not_le.mpr h, not_le.mpr hy]
  have hcont : ContinuousOn H (Icc a b) := by
    intro x hx
    refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => H x) ?_ rfl
    by_cases hzero : f x = 0
    · have hxZ := (hZ x).mpr ⟨hx, hzero⟩
      have hrest := (Z.erase x).eventually_all.mpr fun z hz => hstable (Finset.ne_of_mem_erase hz)
      filter_upwards [hrest.filter_mono nhdsWithin_le_nhds,
        (crossing_signs hzero (hd x hx hzero)).filter_mono nhdsWithin_le_nhds] with y hre hside
      have hsum := Finset.sum_congr rfl hre
      change q y - ∑ z ∈ Z, J z y = q x - ∑ z ∈ Z, J z x
      rw [← Z.sum_erase_add (J · y) hxZ, ← Z.sum_erase_add (J · x) hxZ, hsum]
      rcases lt_trichotomy y x with h | rfl | h
      · have hfy := hside.1 h
        by_cases hv : 0 < deriv f x
        · simp [hv] at hfy; simp [q, J, w, hzero, hv, not_le.mpr h, hfy.ne, not_lt.mpr hfy.le]
        · simp [hv] at hfy; simp [q, J, w, hzero, hv, not_le.mpr h, hfy]; ring
      · rfl
      · have hfy := hside.2 h
        by_cases hv : 0 < deriv f x
        · simp [hv] at hfy; simp [q, J, w, hzero, hv, h.le, hfy]
        · simp [hv] at hfy; simp [q, J, w, hzero, hv, h.le, hfy.ne, not_lt.mpr hfy.le]
    · have hrest : ∀ᶠ y in 𝓝 x, ∀ z ∈ Z, J z y = J z x := by
        apply Z.eventually_all.mpr
        intro z hz
        apply hstable
        rintro rfl
        exact hzero ((hZ z).mp hz).2
      have hq : ∀ᶠ y in 𝓝[Icc a b] x, q y = q x := by
        rcases lt_or_gt_of_ne hzero with h | h
        · filter_upwards [(hc x hx).eventually_lt_const h] with y hy
          simp [q, h.ne, hy.ne, not_lt.mpr h.le, not_lt.mpr hy.le]
        · filter_upwards [(hc x hx).eventually_const_lt h] with y hy; simp [q, h, hy]
      filter_upwards [hrest.filter_mono nhdsWithin_le_nhds, hq] with y hre hqy
      change q y - _ = q x - _; rw [hqy, Finset.sum_congr rfl hre]
  have hconst := (isPreconnected_Icc.image H hcont).subsingleton
    (mem_image_of_mem H (left_mem_Icc.mpr hab)) (mem_image_of_mem H (right_mem_Icc.mpr hab))
  have hleft (z : ℝ) (hz : z ∈ Z) : ¬ z ≤ a := by
    obtain ⟨hzI, hz0⟩ := (hZ z).mp hz
    exact not_le.mpr (lt_of_le_of_ne hzI.1 (fun e => ha (e ▸ hz0)))
  have hright (z : ℝ) (hz : z ∈ Z) : z ≤ b := ((hZ z).mp hz).1.2
  have hA : (∑ z ∈ Z, J z a) = 0 := Finset.sum_eq_zero fun z hz => by simp [J, hleft z hz]
  have hB : (∑ z ∈ Z, J z b) = ∑ z ∈ Z, w z :=
    Finset.sum_congr rfl fun z hz => by simp [J, hright z hz]
  refine ⟨Z, hZ, ?_⟩
  change q a - _ = q b - _ at hconst
  rw [hA, hB] at hconst
  simpa [q, ha, hb, w] using (show ∑ z ∈ Z, w z = q b - q a by omega)

end Real
