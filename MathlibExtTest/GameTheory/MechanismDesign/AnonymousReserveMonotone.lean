/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveMonotone
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Checks for the monotonicity of anonymous-reserve revenue

* A buyer with value `2` for sure: on `[1/2, 2]` the theorem applies with `G = g = 0`, a zero
  density where the virtual value is undefined, and with the atom at the right end `2`.
* Two independent uniform buyers on `[0, 1]`: the slope condition `t ≤ 1 - t` holds on `[0, 1/2]`,
  so the reserve `1/2` earns at least as much as the reserve `0`. On `[1/2, 1]` the condition
  fails and revenue does fall, from at least `3/8` at `1/2` to `0` at `1`.
* A buyer with value `1` for sure, on `[1, 2]`: the atom is at the left end, where the strict lower
  tail `0` differs from the CDF `1` just above it, and revenue falls from `1` to `0`.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- Atom at the right end, zero density inside.
example : anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) (1 / 2) ≤
    anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 2 := by
  refine anonymousReserveRevenue_le_of_revenue_monotone _ (by norm_num) (by norm_num)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => continuousOn_const) (fun _ x _ => hasDerivAt_const x 0)
    (fun _ x _ => by simp) (fun _ x hx => ?_) (fun _ => ?_) (fun _ => ?_)
  · rw [Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (show (2 : ℝ) ∉ Iic x from not_le.2 hx.2)]; simp
  · rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (show (2 : ℝ) ∉ Iio (1 / 2) by norm_num)]; simp
  · rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (show (2 : ℝ) ∉ Iio 2 from lt_irrefl 2)]; simp

/-! ### Two independent uniform buyers -/

/-- The uniform law on `[0, 1]`. -/
private noncomputable def unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unif := ⟨by simp [unif, Real.volume_Icc]⟩

private theorem unif_Iic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (unif (Iic x)).toReal = x := by
  have e : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨h, h', h.trans h1⟩
  rw [unif, Measure.restrict_apply measurableSet_Iic, e, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal h0]

private theorem unif_Iic_of_one_le {x : ℝ} (h1 : 1 ≤ x) : (unif (Iic x)).toReal = 1 := by
  have e : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h', h⟩; exact ⟨h.trans h1, h', h⟩
  rw [unif, Measure.restrict_apply measurableSet_Iic, e, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one]

private theorem unif_Iio {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (unif (Iio x)).toReal = x := by
  have e : Iio x ∩ Icc (0 : ℝ) 1 = Ico 0 x := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨h, h', h.le.trans h1⟩
  rw [unif, Measure.restrict_apply measurableSet_Iio, e, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal h0]

-- On `[0, 1/2]` the slope condition `t · 1 ≤ 1 - t` holds, so the reserve `1/2` earns at least
-- as much as the reserve `0`.
example : anonymousReserveRevenue (fun _ : Fin 2 => unif) 0 ≤
    anonymousReserveRevenue (fun _ : Fin 2 => unif) (1 / 2) :=
  anonymousReserveRevenue_le_of_revenue_monotone _ le_rfl (by norm_num) (fun _ x => x)
    (fun _ _ => 1) (fun _ => continuousOn_id) (fun _ x _ => hasDerivAt_id' x)
    (fun _ x hx => by rw [mul_one]; linarith [hx.2])
    (fun _ x hx => unif_Iic hx.1.le (by linarith [hx.2]))
    (fun _ => unif_Iio le_rfl zero_le_one) (fun _ => unif_Iio (by norm_num) (by norm_num))

-- On `(1/2, 1)` the slope condition fails.
example : ¬ ∀ x ∈ Ioo (1 / 2 : ℝ) 1, x * 1 ≤ 1 - x := fun h => by
  have := h (3 / 4) ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- Two uniform buyers earn nothing at reserve `1`: nobody's value reaches it with positive
probability. -/
private theorem unif_revenue_one : anonymousReserveRevenue (fun _ : Fin 2 => unif) 1 = 0 := by
  have h2 : ∀ t ∈ Ioi (1 : ℝ),
      Measure.pi (fun _ : Fin 2 => unif) {b | t < secondHighestBid b} = 0 := fun t ht => by
    rw [pi_lt_secondHighestBid_eq _ (zero_le_one.trans (le_of_lt ht))]
    simp [unif_Iic_of_one_le (le_of_lt ht)]
  rw [anonymousReserveRevenue_eq _ zero_le_one, setLIntegral_congr_fun measurableSet_Ioi h2,
    lintegral_zero, add_zero, ofReal_mul_pi_le_highestBid _ zero_le_one]
  simp [unif_Iio zero_le_one le_rfl]

-- So revenue falls from `1/2` to `1`: the reserve `1/2` earns at least `3/8 > 0`.
example : ¬ anonymousReserveRevenue (fun _ : Fin 2 => unif) (1 / 2) ≤
    anonymousReserveRevenue (fun _ : Fin 2 => unif) 1 := by
  rw [unif_revenue_one, nonpos_iff_eq_zero, anonymousReserveRevenue_eq _ (by norm_num),
    ofReal_mul_pi_le_highestBid _ (by norm_num)]
  have h : (unif (Iio (1 / 2 : ℝ))).toReal = 1 / 2 := unif_Iio (by norm_num) (by norm_num)
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  intro h0
  have h1 := (add_eq_zero.1 h0).1
  rw [ENNReal.ofReal_eq_zero] at h1
  norm_num at h1

/-! ### An atom at the left end -/

-- For a buyer with value `1` for sure, the strict lower tail at `1` is `0` while the CDF is `1`
-- on `(1, 2)`, so no `G` continuous on `[1, 2]` meets both end conditions.
example : (Measure.dirac (1 : ℝ) (Iio 1)).toReal = 0 ∧
    ∀ x ∈ Ioo (1 : ℝ) 2, (Measure.dirac (1 : ℝ) (Iic x)).toReal = 1 := by
  refine ⟨by simp [Measure.dirac_apply' _ measurableSet_Iio], fun x hx => ?_⟩
  simp [Measure.dirac_apply' _ measurableSet_Iic, hx.1.le]

-- And revenue does fall on `[1, 2]`: `1` at reserve `1`, `0` at reserve `2`.
example : anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (1 : ℝ)) 1 = 1 ∧
    anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (1 : ℝ)) 2 = 0 := by
  have h2 : ∀ t ∈ Ioi (1 : ℝ),
      Measure.pi (fun _ : Fin 1 => Measure.dirac (1 : ℝ)) {b | t < secondHighestBid b} = 0 :=
    fun t ht => by
      rw [pi_lt_secondHighestBid_eq _ (le_of_lt (lt_trans one_pos ht))]
      simp
  have h3 : ∀ t ∈ Ioi (2 : ℝ),
      Measure.pi (fun _ : Fin 1 => Measure.dirac (1 : ℝ)) {b | t < secondHighestBid b} = 0 :=
    fun t ht => h2 t (lt_trans one_lt_two ht)
  refine ⟨?_, ?_⟩
  · rw [anonymousReserveRevenue_eq _ zero_le_one, setLIntegral_congr_fun measurableSet_Ioi h2,
      lintegral_zero, add_zero, ofReal_mul_pi_le_highestBid _ zero_le_one]
    simp [Measure.dirac_apply' _ measurableSet_Iio]
  · rw [anonymousReserveRevenue_eq _ zero_le_two, setLIntegral_congr_fun measurableSet_Ioi h3,
      lintegral_zero, add_zero, ofReal_mul_pi_le_highestBid _ zero_le_two]
    simp [Measure.dirac_apply' _ measurableSet_Iio]

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveRevenue_le_of_revenue_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveRevenue_le_of_revenue_monotone
