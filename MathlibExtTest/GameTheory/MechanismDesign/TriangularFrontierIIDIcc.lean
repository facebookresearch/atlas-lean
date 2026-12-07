/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TriangularFrontierIIDIcc
import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveMonotone
import Mathlib.Tactic.NormNum

/-! # Clients of the anonymous reserve on a shifted compact support

* **`U[1, 2]`, reserve at the lower end.** The virtual value is `2t - 2`, already `0` at the
  lowest type `1`, so the cutoff is `a = 1` itself. For every `n ≥ 1` the ties-buy reserve `1`
  attains the anonymous-reserve benchmark, which is the density optimum. For one buyer:
  `AR(1) = 1 = OPT`, while the reserve `3/2` earns `3/4`.
* **`U[1, 4]`, interior cutoff.** The virtual value is `2t - 4`, with zero `2`. For every
  `n ≥ 1` the reserve `2` attains the benchmark. For one buyer, `AR(2) = 4/3`, so the density
  optimum is `4/3`. The lower end `1` is not a cutoff, and it earns only `1`.
* **The carrier benchmark.** For both laws and every `n ≥ 1`, `optimalSupportRevenue` equals the
  anonymous-reserve benchmark, which is positive, and the ratio is `1`.
* **A false endpoint inference.** The reserve at the lower end always sells at a price of at least
  `a`, but with two `U[1, 2]` buyers it earns at least `9/8`, so not exactly `a = 1`.
* **A false tie inference.** Without a density, ties at the reserve need not be null. For two
  buyers with the point mass at `1`, the ties-buy reserve `1` earns at least `1`, while the
  strict-reserve auction earns `0`.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.TriangularFrontier

namespace MathlibExtTest.GameTheory.MechanismDesign.TriangularFrontierIIDIcc

/-! ### `U[1, 2]` -/

theorem u12_norm : ∫ _t in (1 : ℝ)..2, (1 : ℝ) = 1 := by norm_num

theorem u12_virtual (t : ℝ) : virtualValue (fun _ => (1 : ℝ)) 1 2 u12_norm t = 2 * t - 2 := by
  simp [virtualValue]
  ring

theorem u12_reg : MonotoneOn (virtualValue (fun _ => (1 : ℝ)) 1 2 u12_norm) (Icc 1 2) := by
  intro x _ y _ hxy
  rw [u12_virtual, u12_virtual]
  linarith

theorem u12_cutoff : IsReserveCutoff (fun _ => (1 : ℝ)) 1 2 u12_norm 1 :=
  ⟨⟨le_rfl, by norm_num⟩, fun t ht htr => absurd ht.1 (not_le.2 htr),
    fun t _ ht => by rw [u12_virtual]; linarith⟩

theorem u12_attains {n : ℕ} [Nonempty (Fin n)] :
    anonymousReserveRevenue (iidLawIcc n (fun _ => (1 : ℝ)) 1 2) 1 =
      anonymousReserveBenchmark (iidLawIcc n (fun _ => (1 : ℝ)) 1 2) :=
  anonymousReserveRevenue_cutoff_eq_benchmark zero_le_one (by norm_num) continuousOn_const
    (fun _ _ => one_pos) u12_norm u12_reg u12_cutoff

/-! ### `U[1, 4]` -/

theorem u14_norm : ∫ _t in (1 : ℝ)..4, (1 / 3 : ℝ) = 1 := by norm_num

theorem u14_virtual (t : ℝ) :
    virtualValue (fun _ => (1 / 3 : ℝ)) 1 4 u14_norm t = 2 * t - 4 := by
  simp [virtualValue]
  ring

theorem u14_reg : MonotoneOn (virtualValue (fun _ => (1 / 3 : ℝ)) 1 4 u14_norm) (Icc 1 4) := by
  intro x _ y _ hxy
  rw [u14_virtual, u14_virtual]
  linarith

theorem u14_cutoff : IsReserveCutoff (fun _ => (1 / 3 : ℝ)) 1 4 u14_norm 2 :=
  ⟨⟨by norm_num, by norm_num⟩, fun t _ ht => by rw [u14_virtual]; linarith,
    fun t _ ht => by rw [u14_virtual]; linarith⟩

/-- The lower end is not a cutoff for `U[1, 4]`. -/
theorem u14_not_cutoff_one : ¬ IsReserveCutoff (fun _ => (1 / 3 : ℝ)) 1 4 u14_norm 1 := by
  rintro ⟨-, -, h⟩
  have := h (3 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
  rw [u14_virtual] at this
  norm_num at this

theorem u14_attains {n : ℕ} [Nonempty (Fin n)] :
    anonymousReserveRevenue (iidLawIcc n (fun _ => (1 / 3 : ℝ)) 1 4) 2 =
      anonymousReserveBenchmark (iidLawIcc n (fun _ => (1 / 3 : ℝ)) 1 4) :=
  anonymousReserveRevenue_cutoff_eq_benchmark zero_le_one (by norm_num) continuousOn_const
    (fun _ _ => by norm_num) u14_norm u14_reg u14_cutoff

/-! ### One buyer: exact numbers -/

/-- For one buyer, `AR(r) = r (1 - P(v < r))` for `r ≥ 0`. -/
theorem ar_one {μ : Fin 1 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue μ r = ENNReal.ofReal (r * (1 - (μ 0 (Iio r)).toReal)) := by
  rw [anonymousReserveRevenue_eq _ hr, ofReal_mul_pi_le_highestBid _ hr]
  have htail : ∫⁻ t in Ioi r, Measure.pi μ {b | t < secondHighestBid b} = 0 := by
    refine (setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi
      fun t (ht : r < t) => ?_).trans (by simp)
    have hempty : {b : Fin 1 → ℝ | t < secondHighestBid b} = ∅ := by
      ext b
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact secondHighestBid_le_of_forall_ne (hr.trans ht.le) 0
        fun j hj => absurd (Subsingleton.elim j 0) hj
    rw [hempty, measure_empty]
  rw [htail, add_zero, Fin.prod_univ_one]

theorem u_Iio {c d m x : ℝ} (hm : 0 ≤ m) (hx : x ∈ Icc c d) :
    (valueLaw (fun _ : Fin 1 => fun _ => m) (fun _ => c) (fun _ => d) 0 (Iio x)).toReal =
      m * (x - c) := by
  unfold valueLaw
  rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    setLIntegral_const]
  change (ENNReal.ofReal m * volume (Iio x ∩ Icc c d)).toReal = _
  have hset : Iio x ∩ Icc c d = Ico c x := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [hx.2]⟩
  rw [hset, Real.volume_Ico, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm,
    ENNReal.toReal_ofReal (by linarith [hx.1])]

theorem u14_ar_two :
    anonymousReserveRevenue (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) 2 =
      ENNReal.ofReal (4 / 3) := by
  have : ∀ i, IsProbabilityMeasure (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4 i) := fun _ =>
    isProbabilityMeasure_valueLaw (by norm_num) continuousOn_const (fun _ _ => by norm_num) u14_norm
  rw [ar_one (by norm_num), u_Iio (by norm_num) ⟨by norm_num, by norm_num⟩]
  norm_num

theorem u14_ar_one :
    anonymousReserveRevenue (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) 1 = ENNReal.ofReal 1 := by
  have : ∀ i, IsProbabilityMeasure (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4 i) := fun _ =>
    isProbabilityMeasure_valueLaw (by norm_num) continuousOn_const (fun _ _ => by norm_num) u14_norm
  rw [ar_one zero_le_one, u_Iio (by norm_num) ⟨le_rfl, by norm_num⟩]
  norm_num

/-- One `U[1, 4]` buyer: the density optimum is `4/3`, earned by the reserve `2`. -/
theorem u14_opt :
    ∫ t, ∑ i, optimalPayIcc (fun _ : Fin 1 => fun _ => (1 / 3 : ℝ)) (fun _ => 1) (fun _ => 4)
        (fun _ => u14_norm) t i ∂Measure.pi (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) = 4 / 3 ∧
      anonymousReserveBenchmark (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) =
        ENNReal.ofReal (4 / 3) := by
  have hB : anonymousReserveBenchmark (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) =
      ENNReal.ofReal (4 / 3) := u14_attains.symm.trans u14_ar_two
  refine ⟨?_, hB⟩
  have h := (anonymousReserveBenchmark_eq_ofReal_optimalIcc (n := 1) zero_le_one (by norm_num)
    continuousOn_const (fun _ _ => by norm_num) u14_norm u14_reg).symm.trans hB
  have hpos : 0 ≤ ∫ t, ∑ i, optimalPayIcc (fun _ : Fin 1 => fun _ => (1 / 3 : ℝ)) (fun _ => 1)
      (fun _ => 4) (fun _ => u14_norm) t i
        ∂Measure.pi (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) := by
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.1 hneg))] at h
    exact absurd h.symm (by norm_num)
  exact (ENNReal.ofReal_eq_ofReal_iff hpos (by norm_num)).1 h

/-- The lower end `1` earns only `1 < 4/3`. -/
theorem u14_lower_end_suboptimal :
    anonymousReserveRevenue (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) 1 <
      anonymousReserveBenchmark (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) := by
  rw [u14_ar_one, u14_opt.2, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

theorem u12_ar :
    anonymousReserveRevenue (iidLawIcc 1 (fun _ => (1 : ℝ)) 1 2) 1 = ENNReal.ofReal 1 ∧
      anonymousReserveRevenue (iidLawIcc 1 (fun _ => (1 : ℝ)) 1 2) (3 / 2) =
        ENNReal.ofReal (3 / 4) := by
  have : ∀ i, IsProbabilityMeasure (iidLawIcc 1 (fun _ => (1 : ℝ)) 1 2 i) := fun _ =>
    isProbabilityMeasure_valueLaw (by norm_num) continuousOn_const (fun _ _ => one_pos) u12_norm
  refine ⟨?_, ?_⟩
  · rw [ar_one zero_le_one, u_Iio zero_le_one ⟨le_rfl, by norm_num⟩]; norm_num
  · rw [ar_one (by norm_num), u_Iio zero_le_one ⟨by norm_num, by norm_num⟩]
    norm_num

/-- One `U[1, 2]` buyer: the benchmark is `1`, attained at the lower end. -/
theorem u12_benchmark :
    anonymousReserveBenchmark (iidLawIcc 1 (fun _ => (1 : ℝ)) 1 2) = ENNReal.ofReal 1 :=
  u12_attains.symm.trans u12_ar.1

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.anonymousReserveBenchmark_eq_ofReal_optimalIcc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anonymousReserveBenchmark_eq_ofReal_optimalIcc

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.isGreatest_reserveRevenue_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isGreatest_reserveRevenue_Icc

/-! ### The carrier benchmark `optimalSupportRevenue` -/

/-- `U[1, 2]`, any `n ≥ 1`: the carrier optimum equals the anonymous-reserve benchmark, which is
positive, and their ratio is `1`. -/
theorem u12_carrier {n : ℕ} [Nonempty (Fin n)] :
    anonymousReserveBenchmark (iidLawIcc n (fun _ => (1 : ℝ)) 1 2) =
        ENNReal.ofReal (optimalSupportRevenue (iidLawIcc n (fun _ => (1 : ℝ)) 1 2)) ∧
      0 < (anonymousReserveBenchmark (iidLawIcc n (fun _ => (1 : ℝ)) 1 2)).toReal ∧
      optimalSupportRevenue (iidLawIcc n (fun _ => (1 : ℝ)) 1 2) /
        (anonymousReserveBenchmark (iidLawIcc n (fun _ => (1 : ℝ)) 1 2)).toReal = 1 :=
  ⟨anonymousReserveBenchmark_eq_ofReal_optimalSupportRevenue_Icc zero_le_one (by norm_num)
      continuousOn_const (fun _ _ => one_pos) u12_norm u12_reg,
    optimalSupportRevenue_div_ar_Icc one_pos (by norm_num) continuousOn_const
      (fun _ _ => one_pos) u12_norm u12_reg⟩

/-- `U[1, 4]`, any `n ≥ 1`: the same identification. -/
theorem u14_carrier {n : ℕ} [Nonempty (Fin n)] :
    anonymousReserveBenchmark (iidLawIcc n (fun _ => (1 / 3 : ℝ)) 1 4) =
        ENNReal.ofReal (optimalSupportRevenue (iidLawIcc n (fun _ => (1 / 3 : ℝ)) 1 4)) ∧
      0 < (anonymousReserveBenchmark (iidLawIcc n (fun _ => (1 / 3 : ℝ)) 1 4)).toReal ∧
      optimalSupportRevenue (iidLawIcc n (fun _ => (1 / 3 : ℝ)) 1 4) /
        (anonymousReserveBenchmark (iidLawIcc n (fun _ => (1 / 3 : ℝ)) 1 4)).toReal = 1 :=
  ⟨anonymousReserveBenchmark_eq_ofReal_optimalSupportRevenue_Icc zero_le_one (by norm_num)
      continuousOn_const (fun _ _ => by norm_num) u14_norm u14_reg,
    optimalSupportRevenue_div_ar_Icc one_pos (by norm_num) continuousOn_const
      (fun _ _ => by norm_num) u14_norm u14_reg⟩

/-- One `U[1, 2]` buyer: the carrier optimum is `1`. -/
theorem u12_carrier_one :
    optimalSupportRevenue (iidLawIcc 1 (fun _ => (1 : ℝ)) 1 2) = 1 := by
  have h := (u12_carrier (n := 1)).1.symm.trans u12_benchmark
  have hpos : 0 ≤ optimalSupportRevenue (iidLawIcc 1 (fun _ => (1 : ℝ)) 1 2) :=
    (u12_carrier (n := 1)).2.1.le.trans_eq (by rw [(u12_carrier (n := 1)).1,
      ENNReal.toReal_ofReal (by
        by_contra hneg
        have := (u12_carrier (n := 1)).2.1
        rw [(u12_carrier (n := 1)).1, ENNReal.ofReal_of_nonpos (le_of_lt (not_le.1 hneg))] at this
        simp at this)])
  exact (ENNReal.ofReal_eq_ofReal_iff hpos zero_le_one).1 h

/-- One `U[1, 4]` buyer: the carrier optimum is `4/3`. -/
theorem u14_carrier_one :
    optimalSupportRevenue (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) = 4 / 3 := by
  rw [optimalSupportRevenue_iidLawIcc_eq zero_le_one (by norm_num) continuousOn_const
    (fun _ _ => by norm_num) u14_norm u14_reg]
  exact u14_opt.1

/-- Countercontrol: the one-buyer `U[1, 4]` carrier optimum is not the lower-end revenue `1`. -/
theorem u14_carrier_ne_one :
    optimalSupportRevenue (iidLawIcc 1 (fun _ => (1 / 3 : ℝ)) 1 4) ≠ 1 := by
  rw [u14_carrier_one]; norm_num

/-! ### The lower end earns at least `a`, not exactly `a` -/

theorem u_Iio_fin {k : ℕ} (i : Fin k) {c d m x : ℝ} (hm : 0 ≤ m) (hx : x ∈ Icc c d) :
    (valueLaw (fun _ : Fin k => fun _ => m) (fun _ => c) (fun _ => d) i (Iio x)).toReal =
      m * (x - c) := by
  unfold valueLaw
  rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    setLIntegral_const]
  change (ENNReal.ofReal m * volume (Iio x ∩ Icc c d)).toReal = _
  have hset : Iio x ∩ Icc c d = Ico c x := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [hx.2]⟩
  rw [hset, Real.volume_Ico, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm,
    ENNReal.toReal_ofReal (by linarith [hx.1])]

/-- Two `U[1, 2]` buyers: the reserve `1` (the lower end, a cutoff) earns at least `9/8`, since it
attains the benchmark, and the reserve `3/2` alone already earns `3/2 · (1 - (1/2)^2)`. -/
theorem u12_two_lower_end_ge :
    ENNReal.ofReal (9 / 8) ≤ anonymousReserveRevenue (iidLawIcc 2 (fun _ => (1 : ℝ)) 1 2) 1 := by
  have : ∀ i, IsProbabilityMeasure (iidLawIcc 2 (fun _ => (1 : ℝ)) 1 2 i) := fun _ =>
    isProbabilityMeasure_valueLaw (by norm_num) continuousOn_const (fun _ _ => one_pos) u12_norm
  rw [u12_attains]
  refine le_trans ?_ (anonymousReserveRevenue_le_benchmark _ (r := 3 / 2) (by norm_num))
  rw [anonymousReserveRevenue_eq _ (by norm_num), ofReal_mul_pi_le_highestBid _ (by norm_num)]
  refine le_trans (le_of_eq ?_) le_self_add
  congr 1
  rw [Fin.prod_univ_two, u_Iio_fin 0 zero_le_one ⟨by norm_num, by norm_num⟩,
    u_Iio_fin 1 zero_le_one ⟨by norm_num, by norm_num⟩]
  norm_num

/-- So the claim "the reserve at the lower end `a` earns exactly `a`" fails for two buyers. -/
theorem u12_two_lower_end_ne :
    anonymousReserveRevenue (iidLawIcc 2 (fun _ => (1 : ℝ)) 1 2) 1 ≠ ENNReal.ofReal 1 := by
  intro h
  have := u12_two_lower_end_ge
  rw [h, ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
  norm_num at this

/-! ### Without a density, ties at the reserve are not null -/

theorem pi_dirac_one :
    Measure.pi (fun _ : Fin 2 => Measure.dirac (1 : ℝ)) = Measure.dirac (fun _ : Fin 2 => 1) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Fin.prod_univ_two]
  rw [Measure.dirac_apply' _ (hs 0), Measure.dirac_apply' _ (hs 1)]
  by_cases h0 : (1 : ℝ) ∈ s 0 <;> by_cases h1 : (1 : ℝ) ∈ s 1 <;>
    simp [Set.indicator, Fin.forall_fin_two, h0, h1]

/-- Two buyers with the point mass at `1`: the strict-reserve auction with reserve `1` allocates
nothing at the sure profile, so it earns `0`. -/
theorem dirac_strict_reserve_zero :
    ∫ t, ∑ i, SingleItemReserveAuction.reservePay 1 t i
      ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (1 : ℝ)) = 0 := by
  rw [pi_dirac_one, integral_dirac]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [SingleItemReserveAuction.reservePay_eq_reservePrice_mul zero_le_one _ i zero_le_one]
  have : SingleItemReserveAuction.reserveAlloc 1 (fun _ : Fin 2 => (1 : ℝ)) i = 0 := by
    rw [SingleItemReserveAuction.reserveAlloc, scoreAlloc, scoreWinAlloc_of_not_isScoreWinner]
    rintro ⟨h, -⟩
    simp [SingleItemReserveAuction.reserveScore] at h
  rw [this, mul_zero]

/-- The ties-buy reserve `1` earns at least `1` on the same law. -/
theorem dirac_ties_buy_ge :
    ENNReal.ofReal 1 ≤ anonymousReserveRevenue (fun _ : Fin 2 => Measure.dirac (1 : ℝ)) 1 := by
  unfold anonymousReserveRevenue
  rw [pi_dirac_one, lintegral_dirac]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [reserveReceipt_eq]
  split_ifs with h
  · exact le_max_left _ _
  · exact absurd le_rfl h

/-- So the density bridge `anonymousReserveRevenue r = ofReal (∫ strict reserve revenue)` fails
for point masses. -/
theorem dirac_tie_bridge_fails :
    anonymousReserveRevenue (fun _ : Fin 2 => Measure.dirac (1 : ℝ)) 1 ≠
      ENNReal.ofReal (∫ t, ∑ i, SingleItemReserveAuction.reservePay 1 t i
        ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (1 : ℝ))) := by
  rw [dirac_strict_reserve_zero, ENNReal.ofReal_zero]
  intro h
  have := dirac_ties_buy_ge
  rw [h] at this
  simp at this

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.integral_sum_pay_le_optimalIcc_of_supportAdmissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sum_pay_le_optimalIcc_of_supportAdmissible

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.optimalSupportRevenue_div_ar_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms optimalSupportRevenue_div_ar_Icc

/-! ### One ratio statement on intervals that may start at zero -/

private theorem u02_norm : ∫ _t in (0 : ℝ)..2, (1 / 2 : ℝ) = 1 := by norm_num
private theorem u02_reg : MonotoneOn (virtualValue (fun _ => (1 / 2 : ℝ)) 0 2 u02_norm) (Icc 0 2) := by
  intro x _ y _ hxy
  have h : ∀ t, virtualValue (fun _ => (1 / 2 : ℝ)) 0 2 u02_norm t = 2 * t - 2 := fun t => by
    simp [virtualValue]; ring
  rw [h, h]; linarith

example : 0 < (anonymousReserveBenchmark (iidLawIcc 3 (fun _ => (1 / 2 : ℝ)) 0 2)).toReal ∧
    optimalSupportRevenue (iidLawIcc 3 (fun _ => (1 / 2 : ℝ)) 0 2) /
      (anonymousReserveBenchmark (iidLawIcc 3 (fun _ => (1 / 2 : ℝ)) 0 2)).toReal = 1 :=
  optimalSupportRevenue_div_ar_Icc_of_nonneg le_rfl (by norm_num) continuousOn_const
    (fun _ _ => by norm_num) u02_norm u02_reg

example : 0 < (anonymousReserveBenchmark (iidLawIcc 3 (fun _ => (1 / 3 : ℝ)) 1 4)).toReal ∧
    optimalSupportRevenue (iidLawIcc 3 (fun _ => (1 / 3 : ℝ)) 1 4) /
      (anonymousReserveBenchmark (iidLawIcc 3 (fun _ => (1 / 3 : ℝ)) 1 4)).toReal = 1 :=
  optimalSupportRevenue_div_ar_Icc_of_nonneg zero_le_one (by norm_num) continuousOn_const
    (fun _ _ => by norm_num) u14_norm u14_reg

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.optimalSupportRevenue_div_ar_Icc_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimalSupportRevenue_div_ar_Icc_of_nonneg

end MathlibExtTest.GameTheory.MechanismDesign.TriangularFrontierIIDIcc
