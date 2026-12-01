/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.GameTheory.MechanismDesign.IronedVirtualValuation

open MathlibExt.GameTheory.MechanismDesign.SingleParameter Set MeasureTheory

private theorem uniformTotal : ∫ t in (0 : ℝ)..1, (fun _ : ℝ ↦ (1 : ℝ)) t = 1 := by
  norm_num [intervalIntegral.integral_const]

private theorem uniformVirtual (t : ℝ) : virtualValue (fun _ ↦ 1) 0 1 uniformTotal t =
    2 * t - 1 := by
  simp [virtualValue, intervalIntegral.integral_const]
  ring

private theorem uniformTail (v : ℝ) :
    virtualTail (fun _ ↦ 1) (virtualValue (fun _ ↦ 1) 0 1 uniformTotal) v 1 = v - v ^ 2 := by
  have h₁ : Continuous (fun t : ℝ ↦ 2 * t) := by fun_prop
  have h₂ : Continuous (fun _ : ℝ ↦ (1 : ℝ)) := continuous_const
  simp only [virtualTail, mul_one, uniformVirtual]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable v 1) (h₂.intervalIntegrable v 1),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

-- Uniform values already have nondecreasing virtual values; all tail bounds are equalities.
example : IsIronedVirtualValue (fun _ ↦ 1) 1 uniformTotal (fun t ↦ 2 * t - 1) := by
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

-- The total integral agrees for the flat candidate, but the middle tail does not.
example : ¬ IsIronedVirtualValue (fun _ ↦ 1) 1 uniformTotal (fun _ ↦ 0) := by
  intro h
  have ht := h.tail_le (1 / 2) (by norm_num [Set.mem_Icc])
  rw [uniformTail] at ht
  norm_num [virtualTail] at ht

-- Doubling the uniform virtual value creates a strict gap at the midpoint. Although the
-- candidate is increasing, it cannot satisfy the required local constancy at that point.
example : ¬ IsIronedVirtualValue (fun _ ↦ 1) 1 uniformTotal (fun t ↦ 2 * (2 * t - 1)) := by
  intro h
  have ht (v : ℝ) : virtualTail (fun _ ↦ 1) (fun t ↦ 2 * (2 * t - 1)) v 1 =
      2 * (v - v ^ 2) := by
    calc
      _ = 2 * virtualTail (fun _ ↦ 1) (virtualValue (fun _ ↦ 1) 0 1 uniformTotal) v 1 := by
        simp only [virtualTail, mul_one, uniformVirtual, intervalIntegral.integral_const_mul]
      _ = _ := by rw [uniformTail]
  obtain ⟨ε, he, hloc⟩ := h.locally_constant (1 / 2) (by norm_num [Set.mem_Icc])
    (by rw [uniformTail, ht]; norm_num)
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hb : δ ≤ 1 / 4 := min_le_right _ _
  have hd : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hl := hloc (1 / 2 + δ) ⟨by linarith, by linarith⟩ (by
    rw [add_sub_cancel_left, abs_of_pos hδ]
    exact hd)
  linarith

-- Changing the value at `0` cannot change any integral, but can break monotonicity.
example : ¬ IsIronedVirtualValue (fun _ ↦ 1) 1 uniformTotal
    (fun t ↦ if t = 0 then 5 else 2 * t - 1) := by
  intro h
  have h01 := h.monotoneOn (by norm_num [mem_Icc] : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (by norm_num [mem_Icc] : (1 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num)
  norm_num at h01

-- The constant 1 dominates all uniform tails, but increases the total integral.
example : ¬ IsIronedVirtualValue (fun _ ↦ 1) 1 uniformTotal (fun _ ↦ 1) := by
  intro h
  have htotal := h.total_eq
  rw [uniformTail] at htotal
  norm_num [virtualTail, intervalIntegral.integral_const] at htotal

-- A nonconstant density changes the integral even for a constant value function.
example : virtualTail (fun t ↦ 1 + t) (fun _ ↦ 1) 0 1 = 3 / 2 := by
  have h₁ : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  simp only [virtualTail, one_mul]
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const, integral_id]
  norm_num [smul_eq_mul]

-- Affine integrands on open intervals suffice: changing an endpoint does not affect the integral.
private theorem affineIntegral {g : ℝ → ℝ} {a b m c : ℝ} (hab : a ≤ b)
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

private noncomputable def stepDensity (t : ℝ) : ℝ := if t < 1 / 3 then 2 else 1 / 2

private noncomputable def pooledValue (t : ℝ) : ℝ := min (2 * t - 1 / 2) 0 + max (2 * t - 1) 0

private theorem stepDensity_pos (t : ℝ) : 0 < stepDensity t := by
  unfold stepDensity
  split <;> norm_num

private theorem stepCDF (t : ℝ) (ht : 0 ≤ t) :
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

private theorem stepTotal : ∫ t in (0 : ℝ)..1, stepDensity t = 1 := by
  rw [stepCDF 1 (by norm_num)]
  norm_num

private theorem pooled_zero {t : ℝ} (hl : 1 / 4 ≤ t) (hr : t ≤ 1 / 2) : pooledValue t = 0 := by
  unfold pooledValue
  rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero]

private noncomputable def gapIntegrand (t : ℝ) : ℝ :=
  pooledValue t * stepDensity t - virtualValue stepDensity 0 1 stepTotal t * stepDensity t

private theorem belowPool {t : ℝ} (ht : 0 ≤ t) (hr : t < 1 / 4) : gapIntegrand t = 0 := by
  have hc : t < 1 / 3 := by linarith
  unfold gapIntegrand pooledValue
  rw [virtualValue_mul_density stepTotal (stepDensity_pos t).ne', stepCDF t ht, ite_eq_left hc,
    stepDensity, ite_eq_left hc, min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

private theorem leftPool {t : ℝ} (hl : 1 / 4 ≤ t) (hr : t < 1 / 3) :
    gapIntegrand t = -4 * t + 1 := by
  unfold gapIntegrand
  rw [pooled_zero hl (by linarith), virtualValue_mul_density stepTotal (stepDensity_pos t).ne',
    stepCDF t (by linarith), ite_eq_left hr, stepDensity, ite_eq_left hr]
  ring

private theorem rightPool {t : ℝ} (hl : 1 / 3 ≤ t) (hr : t ≤ 1 / 2) :
    gapIntegrand t = -t + 1 / 2 := by
  unfold gapIntegrand
  rw [pooled_zero (by linarith) hr, virtualValue_mul_density stepTotal (stepDensity_pos t).ne',
    stepCDF t (by linarith), ite_eq_right (not_lt.mpr hl), stepDensity,
    ite_eq_right (not_lt.mpr hl)]
  ring

private theorem abovePool {t : ℝ} (hl : 1 / 2 < t) : gapIntegrand t = 0 := by
  have hc : ¬t < 1 / 3 := not_lt.mpr (by linarith)
  unfold gapIntegrand pooledValue
  rw [virtualValue_mul_density stepTotal (stepDensity_pos t).ne', stepCDF t (by linarith),
    ite_eq_right hc, stepDensity, ite_eq_right hc, min_eq_right (by linarith),
    max_eq_left (by linarith)]
  ring

private theorem integral_gap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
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

private theorem tail_gap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    virtualTail stepDensity pooledValue v 1 - virtualTail stepDensity
      (virtualValue stepDensity 0 1 stepTotal) v 1 = ∫ t in v..1, gapIntegrand t := by
  have hden : IntervalIntegrable stepDensity volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [stepTotal]; exact one_ne_zero)
  have hc : Continuous pooledValue := by unfold pooledValue; fun_prop
  have hbar : IntervalIntegrable (fun t ↦ pooledValue t * stepDensity t) volume 0 1 := by
    simpa only [mul_comm] using hden.mul_continuousOn hc.continuousOn
  have hφ := IsIronedVirtualValue.virtual_mul_density_integrable (hf := stepTotal)
    (by norm_num) (fun t _ ↦ stepDensity_pos t)
  have hv' : uIcc v 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hv.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left hv.1
  exact (intervalIntegral.integral_sub (hbar.mono_set hv') (hφ.mono_set hv')).symm

-- The strict gap is nonempty, and the pooled value is constant throughout it.
example : IsIronedVirtualValue stepDensity 1 stepTotal pooledValue := by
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

example : virtualTail stepDensity (virtualValue stepDensity 0 1 stepTotal) (1 / 3) 1 <
    virtualTail stepDensity pooledValue (1 / 3) 1 := by
  apply sub_pos.mp
  have hv : (1 / 3 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  rw [tail_gap _ hv, integral_gap _ hv]
  norm_num

private noncomputable def prior : FiniteValuePrior 1 where
  value := ![0, 2]
  strictMono_value := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | (exfalso; exact (by decide : ¬ _ < _) hab) | norm_num
  mass := fun _ ↦ 1 / 2
  mass_pos := by intro _; norm_num
  sum_mass := by norm_num [Fin.sum_univ_two]

private theorem middleQuantile : prior.tailQuantile 1 = 1 / 2 := by
  have h := prior.tailQuantile_sub_tailQuantile_succ (1 : Fin 2)
  change prior.tailQuantile 1 - prior.tailQuantile (Fin.last 2) = 1 / 2 at h
  rwa [FiniteValuePrior.tailQuantile_last, sub_zero] at h

private theorem firstKnot : prior.revenueKnot 0 = 0 := by
  norm_num [FiniteValuePrior.revenueKnot, prior]

private theorem middleKnot : prior.revenueKnot 1 = 1 := by
  change 2 * prior.tailQuantile 1 = 1
  norm_num [middleQuantile]

private theorem lastKnot : prior.revenueKnot 2 = 0 := by
  norm_num [FiniteValuePrior.revenueKnot]

private def tent (q : ℝ) : ℝ := min (2 * q) (2 - 2 * q)

private theorem tentConcave : ConcaveOn ℝ (Icc 0 1) tent := by
  have ha : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ ↦ 2 * q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    ring_nf
    exact le_rfl
  have hb : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ ↦ 2 - 2 * q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    linarith only [hab]
  exact ha.inf hb

private theorem tentRevenue : prior.IsRevenueCurve tent := by
  intro i t ht
  fin_cases i
  · change tent ((1 - t) * prior.tailQuantile 1 + t * prior.tailQuantile 0) =
      (1 - t) * prior.revenueKnot 1 + t * prior.revenueKnot 0
    rw [middleQuantile, FiniteValuePrior.tailQuantile_zero, middleKnot, firstKnot]
    unfold tent
    rw [min_eq_right (by linarith [ht.1])]
    ring
  · change tent ((1 - t) * prior.tailQuantile (Fin.last 2) + t * prior.tailQuantile 1) =
      (1 - t) * prior.revenueKnot 2 + t * prior.revenueKnot 1
    rw [FiniteValuePrior.tailQuantile_last, middleQuantile, lastKnot, middleKnot]
    unfold tent
    rw [min_eq_left (by linarith [ht.2])]
    ring

-- The virtual value of the lower type is negative although both prices are nonnegative.
example : prior.AreIronedVirtualValues ![-2, 2] := by
  refine ⟨tent, tent, tentRevenue, IsLeastConcaveMajorant.self tentConcave, ?_⟩
  intro i
  fin_cases i
  · change (-2 : ℝ) = (tent (prior.tailQuantile 0) - tent (prior.tailQuantile 1)) /
      (prior.tailQuantile 0 - prior.tailQuantile 1)
    norm_num [middleQuantile, tent, min_def]
  · change (2 : ℝ) = (tent (prior.tailQuantile 1) - tent (prior.tailQuantile (Fin.last 2))) /
      (prior.tailQuantile 1 - prior.tailQuantile (Fin.last 2))
    rw [FiniteValuePrior.tailQuantile_last, middleQuantile]
    norm_num [tent, min_def]

-- Majorization is not enough: a concave vertical shift of the revenue curve is not least.
example : ¬ IsLeastConcaveMajorant tent (fun q ↦ tent q + 1) := by
  intro h
  have hn := h.least tent tentConcave (fun _ _ ↦ le_rfl) 0 (by norm_num [Set.mem_Icc])
  linarith

-- An interpolant is determined at every quantile, not just at the knots.
private theorem priorRevenue_eq {R : ℝ → ℝ} (hR : prior.IsRevenueCurve R) :
    ∀ q ∈ Icc (0 : ℝ) 1, R q = tent q := by
  intro q hq
  rcases le_total q (1 / 2) with hq₂ | hq₂
  · have h := hR 1 (2 * q) ⟨by linarith [hq.1], by linarith⟩
    change R ((1 - 2 * q) * prior.tailQuantile (Fin.last 2) + (2 * q) * prior.tailQuantile 1) =
      (1 - 2 * q) * prior.revenueKnot 2 + (2 * q) * prior.revenueKnot 1 at h
    rw [FiniteValuePrior.tailQuantile_last, middleQuantile, lastKnot, middleKnot] at h
    rw [show (1 - 2 * q) * 0 + (2 * q) * (1 / 2) = q by ring] at h
    rw [h]
    unfold tent
    rw [min_eq_left (by linarith)]
    ring
  · have h := hR 0 (2 * q - 1) ⟨by linarith, by linarith [hq.2]⟩
    change R ((1 - (2 * q - 1)) * prior.tailQuantile 1 + (2 * q - 1) * prior.tailQuantile 0) =
      (1 - (2 * q - 1)) * prior.revenueKnot 1 + (2 * q - 1) * prior.revenueKnot 0 at h
    rw [middleQuantile, FiniteValuePrior.tailQuantile_zero, middleKnot, firstKnot] at h
    rw [show (1 - (2 * q - 1)) * (1 / 2) + (2 * q - 1) * 1 = q by ring] at h
    rw [h]
    unfold tent
    rw [min_eq_right (by linarith)]
    ring

-- The top slope of the tent is 2, regardless of which witnessing curves are supplied.
example : ¬ prior.AreIronedVirtualValues ![-2, 1] := by
  rintro ⟨R, C, hR, hC, hbar⟩
  have hRt := priorRevenue_eq hR
  have hCt : ∀ q ∈ Icc (0 : ℝ) 1, C q = tent q := by
    intro q hq
    refine le_antisymm ?_ ?_
    · exact hC.least tent tentConcave (fun r hr ↦ le_of_eq (hRt r hr)) q hq
    · have hle := hC.le_majorant q hq
      rwa [hRt q hq] at hle
  have h := hbar 1
  change (1 : ℝ) = (C (prior.tailQuantile 1) - C (prior.tailQuantile (Fin.last 2))) /
    (prior.tailQuantile 1 - prior.tailQuantile (Fin.last 2)) at h
  rw [FiniteValuePrior.tailQuantile_last, middleQuantile,
    hCt (1 / 2) (by norm_num [mem_Icc]), hCt 0 (by norm_num [mem_Icc])] at h
  norm_num [tent, min_def] at h

-- This quadratic agrees at the knots but gives 3/4 instead of 1/2 at quantile 3/4.
example : ¬ prior.IsRevenueCurve (fun q ↦ 2 * q * (2 - 2 * q)) := by
  intro h
  have hv := priorRevenue_eq h (3 / 4) (by norm_num [mem_Icc])
  norm_num [tent, min_def] at hv

-- Three support points can give a nonconcave revenue curve. The middle knot here is lifted;
-- its segment and the lowest type's segment then have the same ironed slope.
private noncomputable def irregularPrior : FiniteValuePrior 2 where
  value := ![1, 3, 10]
  strictMono_value := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | (exfalso; exact (by decide : ¬ _ < _) hab) | norm_num
  mass := ![1 / 2, 1 / 4, 1 / 4]
  mass_pos := by intro i; fin_cases i <;> norm_num
  sum_mass := by
    show (∑ i : Fin 3, ![(1 / 2 : ℝ), 1 / 4, 1 / 4] i) = 1
    rw [Fin.sum_univ_three]
    norm_num

private theorem highQuantile : irregularPrior.tailQuantile 2 = 1 / 4 := by
  have h := irregularPrior.tailQuantile_sub_tailQuantile_succ (2 : Fin 3)
  change irregularPrior.tailQuantile 2 - irregularPrior.tailQuantile (Fin.last 3) = 1 / 4 at h
  rwa [FiniteValuePrior.tailQuantile_last, sub_zero] at h

private theorem halfQuantile : irregularPrior.tailQuantile 1 = 1 / 2 := by
  have h := irregularPrior.tailQuantile_sub_tailQuantile_succ (1 : Fin 3)
  change irregularPrior.tailQuantile 1 - irregularPrior.tailQuantile 2 = 1 / 4 at h
  rw [highQuantile] at h
  linarith

private theorem knot0 : irregularPrior.revenueKnot 0 = 1 := by
  change 1 * irregularPrior.tailQuantile 0 = 1
  simp

private theorem knot1 : irregularPrior.revenueKnot 1 = 3 / 2 := by
  change 3 * irregularPrior.tailQuantile 1 = 3 / 2
  norm_num [halfQuantile]

private theorem knot2 : irregularPrior.revenueKnot 2 = 5 / 2 := by
  change 10 * irregularPrior.tailQuantile 2 = 5 / 2
  norm_num [highQuantile]

private theorem knot3 : irregularPrior.revenueKnot 3 = 0 := by
  norm_num [FiniteValuePrior.revenueKnot]

private noncomputable def rawRevenue (q : ℝ) : ℝ :=
  if q < 1 / 4 then 10 * q else if q < 1 / 2 then 7 / 2 - 4 * q else 2 - q

private def ironedRevenue (q : ℝ) : ℝ := min (10 * q) (3 - 2 * q)

private theorem rawRevenue_correct : irregularPrior.IsRevenueCurve rawRevenue := by
  intro i t ht
  fin_cases i
  · change rawRevenue ((1 - t) * irregularPrior.tailQuantile 1 +
        t * irregularPrior.tailQuantile 0) =
      (1 - t) * irregularPrior.revenueKnot 1 + t * irregularPrior.revenueKnot 0
    rw [halfQuantile, FiniteValuePrior.tailQuantile_zero, knot1, knot0]
    unfold rawRevenue
    split_ifs <;> linarith [ht.1]
  · change rawRevenue ((1 - t) * irregularPrior.tailQuantile 2 +
        t * irregularPrior.tailQuantile 1) =
      (1 - t) * irregularPrior.revenueKnot 2 + t * irregularPrior.revenueKnot 1
    rw [highQuantile, halfQuantile, knot2, knot1]
    unfold rawRevenue
    split_ifs <;> linarith [ht.1, ht.2]
  · change rawRevenue ((1 - t) * irregularPrior.tailQuantile (Fin.last 3) +
        t * irregularPrior.tailQuantile 2) =
      (1 - t) * irregularPrior.revenueKnot 3 + t * irregularPrior.revenueKnot 2
    rw [FiniteValuePrior.tailQuantile_last, highQuantile, knot3, knot2]
    unfold rawRevenue
    split_ifs <;> linarith [ht.1, ht.2]

private theorem ironedRevenue_least : IsLeastConcaveMajorant rawRevenue ironedRevenue := by
  have ha : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ ↦ 10 * q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    ring_nf
    exact le_rfl
  have hb : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ ↦ 3 - 2 * q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    linarith only [hab]
  refine ⟨ha.inf hb, ?_, ?_⟩
  · intro q hq
    unfold ironedRevenue rawRevenue
    apply le_min <;> split_ifs <;> linarith [hq.1, hq.2]
  · intro D hD hle q hq
    have h0 := hle 0 (by norm_num [mem_Icc])
    have h₄ := hle (1 / 4) (by norm_num [mem_Icc])
    have h1 := hle 1 (by norm_num [mem_Icc])
    norm_num [rawRevenue] at h0 h₄ h1
    by_cases hq' : q ≤ 1 / 4
    · have ha' : 0 ≤ 1 - 4 * q := by linarith
      have hb' : 0 ≤ 4 * q := by linarith [hq.1]
      have hh := hD.2 (x := 0) (by norm_num [mem_Icc]) (y := 1 / 4)
        (by norm_num [mem_Icc]) ha' hb' (by ring)
      simp only [smul_eq_mul] at hh
      rw [show (1 - 4 * q) * 0 + (4 * q) * (1 / 4) = q by ring] at hh
      refine (min_le_left _ _).trans ?_
      linarith only [hh, mul_le_mul_of_nonneg_left h0 ha', mul_le_mul_of_nonneg_left h₄ hb']
    · let a : ℝ := (4 - 4 * q) / 3
      let b : ℝ := (4 * q - 1) / 3
      have ha' : 0 ≤ a := by dsimp [a]; linarith [hq.2]
      have hb' : 0 ≤ b := by dsimp [b]; linarith
      have hh := hD.2 (x := 1 / 4) (by norm_num [mem_Icc]) (y := 1)
        (by norm_num [mem_Icc]) ha' hb' (by dsimp [a, b]; ring)
      simp only [smul_eq_mul] at hh
      rw [show a * (1 / 4) + b * 1 = q by dsimp [a, b]; ring] at hh
      refine (min_le_right _ _).trans ?_
      have hs := add_le_add (mul_le_mul_of_nonneg_left h₄ ha') (mul_le_mul_of_nonneg_left h1 hb')
      calc
        3 - 2 * q = a * (5 / 2) + b * 1 := by dsimp [a, b]; ring
        _ ≤ D q := hs.trans hh

example : irregularPrior.AreIronedVirtualValues ![-2, -2, 10] := by
  refine ⟨rawRevenue, ironedRevenue, rawRevenue_correct, ironedRevenue_least, ?_⟩
  intro i
  fin_cases i
  · change (-2 : ℝ) = (ironedRevenue (irregularPrior.tailQuantile 0) -
        ironedRevenue (irregularPrior.tailQuantile 1)) /
      (irregularPrior.tailQuantile 0 - irregularPrior.tailQuantile 1)
    norm_num [ironedRevenue, halfQuantile, min_def]
  · change (-2 : ℝ) = (ironedRevenue (irregularPrior.tailQuantile 1) -
        ironedRevenue (irregularPrior.tailQuantile 2)) /
      (irregularPrior.tailQuantile 1 - irregularPrior.tailQuantile 2)
    norm_num [ironedRevenue, halfQuantile, highQuantile, min_def]
  · change (10 : ℝ) = (ironedRevenue (irregularPrior.tailQuantile 2) -
        ironedRevenue (irregularPrior.tailQuantile (Fin.last 3))) /
      (irregularPrior.tailQuantile 2 - irregularPrior.tailQuantile (Fin.last 3))
    rw [FiniteValuePrior.tailQuantile_last, highQuantile]
    norm_num [ironedRevenue, min_def]

end MathlibExtTest.GameTheory.MechanismDesign.IronedVirtualValuation
