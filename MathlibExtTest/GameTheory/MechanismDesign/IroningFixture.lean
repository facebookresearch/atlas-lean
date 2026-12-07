/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ironing fixtures

Two densities on `[0, 1]` shared by the ironing tests: the uniform density, whose virtual value
`2t - 1` is its own ironed value, and an irregular step density, `2` below `1/3` and `1/2`
above, whose ironed value pools `[1/4, 1/2]`, where the tail inequality is strict.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.IroningFixture

open MathlibExt.GameTheory.MechanismDesign.SingleParameter Set MeasureTheory

/-- The uniform density on `[0, 1]` has total mass `1`. -/
theorem uniformTotal : ∫ t in (0 : ℝ)..1, (fun _ : ℝ ↦ (1 : ℝ)) t = 1 := by
  norm_num [intervalIntegral.integral_const]

/-- The uniform virtual value is `2t - 1`. -/
theorem uniformVirtual (t : ℝ) : virtualValue (fun _ ↦ 1) 0 1 uniformTotal t =
    2 * t - 1 := by
  simp [virtualValue, intervalIntegral.integral_const]
  ring

/-- The uniform virtual value's tail integral from `v` is `v - v²`. -/
theorem uniformTail (v : ℝ) :
    virtualTail (fun _ ↦ 1) (virtualValue (fun _ ↦ 1) 0 1 uniformTotal) v 1 = v - v ^ 2 := by
  have h₁ : Continuous (fun t : ℝ ↦ 2 * t) := by fun_prop
  have h₂ : Continuous (fun _ : ℝ ↦ (1 : ℝ)) := continuous_const
  simp only [virtualTail, mul_one, uniformVirtual]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable v 1) (h₂.intervalIntegrable v 1),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

/-- Integrals of integrands that are affine on the open interval: changing an endpoint does not
affect the integral. -/
theorem affineIntegral {g : ℝ → ℝ} {a b m c : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Ioo a b, g t = m * t + c) :
    IntervalIntegrable g volume a b ∧ ∫ t in a..b, g t =
      m * ((b ^ 2 - a ^ 2) / 2) + c * (b - a) := by
  have hm : Continuous (fun t : ℝ ↦ m * t) := by fun_prop
  have hc : Continuous (fun _ : ℝ ↦ c) := continuous_const
  refine ⟨((hm.add hc).intervalIntegrable a b).congr_uIoo ?_, ?_⟩
  · rw [uIoo_of_le hab]
    intro t ht
    exact (hg t ht).symm
  · rw [intervalIntegral.integral_congr_Ioo_of_le hab hg,
      intervalIntegral.integral_add (hm.intervalIntegrable a b) (hc.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    rw [smul_eq_mul, mul_comm (b - a)]

/-- A step density: `2` below `1/3` and `1/2` above. -/
noncomputable def stepDensity (t : ℝ) : ℝ := if t < 1 / 3 then 2 else 1 / 2

/-- The ironed value of `stepDensity`, which pools `[1/4, 1/2]`. -/
noncomputable def pooledValue (t : ℝ) : ℝ := min (2 * t - 1 / 2) 0 + max (2 * t - 1) 0

/-- The step density is positive. -/
theorem stepDensity_pos (t : ℝ) : 0 < stepDensity t := by
  unfold stepDensity
  split <;> norm_num

/-- The distribution function of the step density. -/
theorem stepCDF (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in 0..t, stepDensity s) = if t < 1 / 3 then 2 * t else (1 + t) / 2 := by
  have low {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 3) :=
    affineIntegral (g := stepDensity) (m := 0) (c := 2) hb (fun s hs ↦ by
      rw [stepDensity, ite_eq_left (hs.2.trans_le hb'), zero_mul, zero_add])
  by_cases hc : t < 1 / 3
  · rw [ite_eq_left hc, (low ht hc.le).2]
    ring
  · have ha := low (by norm_num) le_rfl
    have hb := affineIntegral (g := stepDensity) (m := 0) (c := 1 / 2) (not_lt.mp hc)
      (fun s hs ↦ by rw [stepDensity, ite_eq_right (not_lt.mpr hs.1.le), zero_mul, zero_add])
    rw [ite_eq_right hc, ← intervalIntegral.integral_add_adjacent_intervals ha.1 hb.1,
      ha.2, hb.2]
    ring

/-- The step density has total mass `1` on `[0, 1]`. -/
theorem stepTotal : ∫ t in (0 : ℝ)..1, stepDensity t = 1 := by
  rw [stepCDF 1 (by norm_num)]
  norm_num

/-- The pooled value vanishes on `[1/4, 1/2]`. -/
theorem pooled_zero {t : ℝ} (hl : 1 / 4 ≤ t) (hr : t ≤ 1 / 2) : pooledValue t = 0 := by
  unfold pooledValue
  rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero]

/-- The integrand `(pooledValue - φ) f` of the tail gap. -/
noncomputable def gapIntegrand (t : ℝ) : ℝ :=
  pooledValue t * stepDensity t - virtualValue stepDensity 0 1 stepTotal t * stepDensity t

/-- Below the pool the gap integrand vanishes. -/
theorem belowPool {t : ℝ} (ht : 0 ≤ t) (hr : t < 1 / 4) : gapIntegrand t = 0 := by
  have hc : t < 1 / 3 := by linarith
  unfold gapIntegrand pooledValue
  rw [virtualValue_mul_density stepTotal (stepDensity_pos t).ne', stepCDF t ht, ite_eq_left hc,
    stepDensity, ite_eq_left hc, min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

/-- On the left part of the pool the gap integrand is affine. -/
theorem leftPool {t : ℝ} (hl : 1 / 4 ≤ t) (hr : t < 1 / 3) :
    gapIntegrand t = -4 * t + 1 := by
  unfold gapIntegrand
  rw [pooled_zero hl (by linarith), virtualValue_mul_density stepTotal (stepDensity_pos t).ne',
    stepCDF t (by linarith), ite_eq_left hr, stepDensity, ite_eq_left hr]
  ring

/-- On the right part of the pool the gap integrand is affine. -/
theorem rightPool {t : ℝ} (hl : 1 / 3 ≤ t) (hr : t ≤ 1 / 2) :
    gapIntegrand t = -t + 1 / 2 := by
  unfold gapIntegrand
  rw [pooled_zero (by linarith) hr, virtualValue_mul_density stepTotal (stepDensity_pos t).ne',
    stepCDF t (by linarith), ite_eq_right (not_lt.mpr hl), stepDensity,
    ite_eq_right (not_lt.mpr hl)]
  ring

/-- Above the pool the gap integrand vanishes. -/
theorem abovePool {t : ℝ} (hl : 1 / 2 < t) : gapIntegrand t = 0 := by
  have hc : ¬t < 1 / 3 := not_lt.mpr (by linarith)
  unfold gapIntegrand pooledValue
  rw [virtualValue_mul_density stepTotal (stepDensity_pos t).ne', stepCDF t (by linarith),
    ite_eq_right hc, stepDensity, ite_eq_right hc, min_eq_right (by linarith),
    max_eq_left (by linarith)]
  ring

/-- The tail integral of the gap integrand, piece by piece. -/
theorem integral_gap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ t in v..1, gapIntegrand t =
      if v ≤ 1 / 4 then 0 else if v ≤ 1 / 3 then 2 * (v - 1 / 4) ^ 2
        else if v ≤ 1 / 2 then (v - 1 / 2) ^ 2 / 2 else 0 := by
  have lo {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1 / 4) :=
    affineIntegral (g := gapIntegrand) (m := 0) (c := 0) h₁ (fun t ht ↦ by
      simpa using belowPool (h₀.trans ht.1.le) ht.2)
  have l {a : ℝ} (h₀ : 1 / 4 ≤ a) (h₁ : a ≤ 1 / 3) :=
    affineIntegral (g := gapIntegrand) (m := -4) (c := 1) h₁
      (fun t ht ↦ leftPool (h₀.trans ht.1.le) ht.2)
  have r {a : ℝ} (h₀ : 1 / 3 ≤ a) (h₁ : a ≤ 1 / 2) :=
    affineIntegral (g := gapIntegrand) (m := -1) (c := 1 / 2) h₁
      (fun t ht ↦ by simpa only [neg_mul, one_mul] using rightPool (h₀.trans ht.1.le) ht.2.le)
  have hi {a : ℝ} (h₀ : 1 / 2 ≤ a) (h₁ : a ≤ 1) :=
    affineIntegral (g := gapIntegrand) (m := 0) (c := 0) h₁ (fun t ht ↦ by
      simpa using abovePool (h₀.trans_lt ht.1))
  have l₀ := l (a := 1 / 4) le_rfl (by norm_num)
  have r₀ := r (a := 1 / 3) le_rfl (by norm_num)
  have h₀ := hi (a := 1 / 2) le_rfl (by norm_num)
  by_cases hv₁ : v ≤ 1 / 4
  · have lv := lo hv.1 hv₁
    rw [ite_eq_left hv₁, ← intervalIntegral.integral_add_adjacent_intervals lv.1
      (l₀.1.trans (r₀.1.trans h₀.1)), ← intervalIntegral.integral_add_adjacent_intervals l₀.1
      (r₀.1.trans h₀.1), ← intervalIntegral.integral_add_adjacent_intervals r₀.1 h₀.1,
      lv.2, l₀.2, r₀.2, h₀.2]
    norm_num
  rw [ite_eq_right hv₁]
  by_cases hv₂ : v ≤ 1 / 3
  · have lv := l (le_of_not_ge hv₁) hv₂
    rw [ite_eq_left hv₂, ← intervalIntegral.integral_add_adjacent_intervals lv.1
      (r₀.1.trans h₀.1), ← intervalIntegral.integral_add_adjacent_intervals r₀.1 h₀.1,
      lv.2, r₀.2, h₀.2]
    ring
  rw [ite_eq_right hv₂]
  by_cases hv₃ : v ≤ 1 / 2
  · have rv := r (le_of_not_ge hv₂) hv₃
    rw [ite_eq_left hv₃, ← intervalIntegral.integral_add_adjacent_intervals rv.1 h₀.1,
      rv.2, h₀.2]
    ring
  rw [ite_eq_right hv₃, (hi (le_of_not_ge hv₃) hv.2).2]
  ring

/-- The tail gap of the pooled value is the tail integral of the gap integrand. -/
theorem tail_gap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    virtualTail stepDensity pooledValue v 1 - virtualTail stepDensity
      (virtualValue stepDensity 0 1 stepTotal) v 1 = ∫ t in v..1, gapIntegrand t := by
  have hden : IntervalIntegrable stepDensity volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [stepTotal]; exact one_ne_zero)
  have hc : Continuous pooledValue := by unfold pooledValue; fun_prop
  have hbar : IntervalIntegrable (fun t ↦ pooledValue t * stepDensity t) volume 0 1 := by
    simpa only [mul_comm] using hden.mul_continuousOn hc.continuousOn
  have hφ := intervalIntegrable_virtualValue_mul (hf := stepTotal)
    (by norm_num) (fun t _ ↦ stepDensity_pos t)
  have hv' : uIcc v 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hv.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left hv.1
  exact (intervalIntegral.integral_sub (hbar.mono_set hv') (hφ.mono_set hv')).symm

/-- Uniform values already have nondecreasing virtual values; all tail bounds are equalities. -/
theorem uniform_isIronedVirtualValue :
    IsIronedVirtualValue (fun _ ↦ 1) 1 uniformTotal (fun t ↦ 2 * t - 1) := by
  have he : virtualValue (fun _ ↦ 1) 0 1 uniformTotal = fun t ↦ 2 * t - 1 :=
    funext uniformVirtual
  refine ⟨by norm_num, fun _ _ ↦ one_pos, fun _ _ _ _ hab ↦ by linarith,
    ?_, ?_, ?_⟩
  · intro v _
    rw [he]
  · rw [he]
  · intro v _ hg
    rw [he] at hg
    exact (lt_irrefl _ hg).elim

/-- The step density's pooled value is an ironed virtual value: the strict gap is nonempty, and
the pooled value is constant throughout it. -/
theorem step_isIronedVirtualValue : IsIronedVirtualValue stepDensity 1 stepTotal pooledValue := by
  refine ⟨by norm_num, fun t _ ↦ stepDensity_pos t, ?_, ?_, ?_, ?_⟩
  · intro x _ y _ hxy
    unfold pooledValue
    exact add_le_add (min_le_min (by linarith) le_rfl) (max_le_max (by linarith) le_rfl)
  · intro v hv
    apply sub_nonneg.mp
    rw [tail_gap v hv, integral_gap v hv]
    split_ifs <;> positivity
  · apply sub_eq_zero.mp
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
    rw [tail_gap 0 h₀, integral_gap 0 h₀]
    norm_num
  · intro v hv hg
    have hp := sub_pos.mpr hg
    rw [tail_gap v hv, integral_gap v hv] at hp
    have hl : 1 / 4 < v := by
      by_contra! hn
      rw [ite_eq_left hn] at hp
      exact (lt_irrefl 0 hp).elim
    have hr : v < 1 / 2 := by
      by_contra! hn
      have h₁ : ¬ v ≤ 1 / 4 := by linarith
      have h₂ : ¬ v ≤ 1 / 3 := by linarith
      rcases eq_or_lt_of_le hn with he | he
      · subst v
        norm_num at hp
      · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right he.not_ge] at hp
        exact (lt_irrefl 0 hp).elim
    let ε : ℝ := min (v - 1 / 4) (1 / 2 - v)
    refine ⟨ε, lt_min (sub_pos.mpr hl) (sub_pos.mpr hr), ?_⟩
    intro t _ ht
    have h₁ : ε ≤ v - 1 / 4 := min_le_left _ _
    have h₂ : ε ≤ 1 / 2 - v := min_le_right _ _
    rw [pooled_zero (by linarith only [(abs_lt.mp ht).1, h₁])
      (by linarith only [(abs_lt.mp ht).2, h₂]), pooled_zero hl.le hr.le]

end MathlibExtTest.GameTheory.MechanismDesign.IroningFixture
