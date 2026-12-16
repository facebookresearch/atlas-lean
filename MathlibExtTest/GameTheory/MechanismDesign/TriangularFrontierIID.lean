/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TriangularFrontierIID
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concrete two-uniform client and axiom guards for `TriangularFrontierIID`

* On two independent `U[0, 1]` buyers, verifies `optimalSupportRevenue = 5 / 12`,
  `anonymousReserveBenchmark = ENNReal.ofReal (5 / 12)`, `OPT / AR = 1`, membership
  `1 ∈ regularOptToARRatios`, and strict separation `AP < AR` (`AP ≤ 2 / (3 * √3) < 5 / 12`).
* Guards every exported theorem of `TriangularFrontierIID`, including the general `[a, b]`
  lemmas, to `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.TriangularFrontierIID

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
open MathlibExt.GameTheory.MechanismDesign.TriangularFrontier

private lemma unif_norm : ∫ _t in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp

private lemma unif_virtual (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 0 1 unif_norm t = 2 * t - 1 := by
  unfold virtualValue
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, div_one]
  ring

private lemma unif_reg : MonotoneOn (virtualValue (fun _ => (1 : ℝ)) 0 1 unif_norm) (Icc 0 1) := by
  intro x _ y _ hxy
  rw [unif_virtual, unif_virtual]
  linarith

private lemma iidLaw_unif_eq :
    iidLaw 2 (fun _ => (1 : ℝ)) 1 = fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1) := by
  funext i
  unfold iidLaw valueLaw
  simp only [ENNReal.ofReal_one]
  exact withDensity_one

private lemma isRegular_unitUnif : IsRegular (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hacc : ∀ p ∈ Icc (0 : ℝ) 1, acceptProb (volume.restrict (Icc (0 : ℝ) 1)) p = 1 - p := by
    intro p hp
    rw [acceptProb, measureReal_restrict_apply measurableSet_Ici]
    have hset : Ici p ∩ Icc (0 : ℝ) 1 = Icc p 1 := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hp.1.trans h1, h2⟩⟩
    rw [hset, Real.volume_real_Icc_of_le hp.2]
  have hqp : ∀ q ∈ Ioc (0 : ℝ) 1, quantilePrice (volume.restrict (Icc (0 : ℝ) 1)) q = 1 - q := by
    intro q hq
    have hset : {v | q ≤ acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v} = Iic (1 - q) := by
      ext v
      change q ≤ acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v ↔ v ≤ 1 - q
      constructor
      · intro h
        by_contra hv
        push Not at hv
        rcases le_or_gt v 1 with hv1 | hv1
        · rw [hacc v ⟨by linarith [hq.2], hv1⟩] at h; linarith
        · have h0 : acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v = 0 := by
            rw [acceptProb, measureReal_restrict_apply measurableSet_Ici]
            have : Ici v ∩ Icc (0 : ℝ) 1 = ∅ := by
              ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false,
                not_and]; intro h1 _ h3; linarith
            simp [this]
          linarith [hq.1]
      · intro hv
        rcases le_or_gt 0 v with hv0 | hv0
        · rw [hacc v ⟨hv0, by linarith [hq.1]⟩]; linarith
        · have h1 : acceptProb (volume.restrict (Icc (0 : ℝ) 1)) 0 ≤
              acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v := acceptProb_antitone hv0.le
          rw [hacc 0 ⟨le_rfl, zero_le_one⟩] at h1
          linarith [hq.2]
    rw [quantilePrice, hset, csSup_Iic]
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hm : a * x + b * y ∈ Ioc (0 : ℝ) 1 := by
    simpa only [smul_eq_mul] using convex_Ioc (0 : ℝ) 1 hx hy ha hb hab
  simp only [revenueCurve, smul_eq_mul, hqp x hx, hqp y hy, hqp _ hm]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- For two independent `U[0, 1]` buyers, `optimalSupportRevenue / AR = 1` and
`1 ∈ regularOptToARRatios`. -/
example : optimalSupportRevenue (iidLaw 2 (fun _ => (1 : ℝ)) 1) /
    (anonymousReserveBenchmark (iidLaw 2 (fun _ => (1 : ℝ)) 1)).toReal = 1 ∧
    (1 : ℝ) ∈ regularOptToARRatios := by
  have hratio := iid_regular_density_optimalSupportRevenue_div_ar_eq_one (n := 2) one_pos
    continuousOn_const (fun _ _ => one_pos) unif_norm unif_reg
  refine ⟨hratio, ?_⟩
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure (iidLaw 2 (fun _ => (1 : ℝ)) 1 i) := fun _ =>
    isProbabilityMeasure_valueLaw one_pos continuousOn_const (fun _ _ => one_pos) unif_norm
  refine ⟨2, inferInstance, fun i => ⟨iidLaw 2 (fun _ => (1 : ℝ)) 1 i, hprob i⟩, ?_, ?_, ?_,
    hratio.symm⟩
  · intro i
    change (iidLaw 2 (fun _ => (1 : ℝ)) 1 i) (Iio 0) = 0
    have h := congrFun iidLaw_unif_eq i
    rw [h, Measure.restrict_apply measurableSet_Iio]
    have : Iio (0 : ℝ) ∩ Icc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    simp [this]
  · intro i
    change IsRegular (iidLaw 2 (fun _ => (1 : ℝ)) 1 i)
    rw [congrFun iidLaw_unif_eq i]
    exact isRegular_unitUnif
  · change 0 < anonymousReserveBenchmark (iidLaw 2 (fun _ => (1 : ℝ)) 1)
    rw [anonymousReserveBenchmark_eq_ofReal_iidOptimal one_pos continuousOn_const
      (fun _ _ => one_pos) unif_norm unif_reg]
    exact ENNReal.ofReal_pos.2 (iidOptimalRevenue_pos (n := 2) one_pos continuousOn_const
      (fun _ _ => one_pos) unif_norm unif_reg)

/-- For two independent `U[0, 1]` buyers, `OPT = 5 / 12`, `AR = ofReal (5 / 12)`, and `AP < AR`. -/
example : optimalSupportRevenue (iidLaw 2 (fun _ => (1 : ℝ)) 1) = 5 / 12 ∧
    anonymousReserveBenchmark (iidLaw 2 (fun _ => (1 : ℝ)) 1) = ENNReal.ofReal (5 / 12) ∧
    anonymousPricingBenchmark (iidLaw 2 (fun _ => (1 : ℝ)) 1) <
      anonymousReserveBenchmark (iidLaw 2 (fun _ => (1 : ℝ)) 1) := by
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure (iidLaw 2 (fun _ => (1 : ℝ)) 1 i) := fun _ =>
    isProbabilityMeasure_valueLaw one_pos continuousOn_const (fun _ _ => one_pos) unif_norm
  have hprobU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hIio : ∀ r : ℝ, 0 ≤ r →
      (volume.restrict (Icc (0 : ℝ) 1)).real (Iio r) = min r 1 := by
    intro r hr
    rw [measureReal_restrict_apply measurableSet_Iio]
    have hset : Iio r ∩ Icc (0 : ℝ) 1 = if r ≤ 1 then Ico 0 r else Icc 0 1 := by
      split_ifs with h1
      · ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a, b.le.trans h1⟩⟩
      · ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc]
        exact ⟨fun ⟨_, b⟩ => b, fun b => ⟨b.2.trans_lt (not_le.1 h1), b⟩⟩
    rw [hset]
    split_ifs with h1
    · rw [Real.volume_real_Ico_of_le hr, sub_zero, min_eq_left h1]
    · rw [Real.volume_real_Icc, sub_zero, min_eq_right (not_le.1 h1).le]; norm_num
  have hAP_le : anonymousPricingBenchmark (iidLaw 2 (fun _ => (1 : ℝ)) 1) ≤
      ENNReal.ofReal (2 / (3 * Real.sqrt 3)) := by
    refine (anonymousPricingBenchmark_le_iff _).2 fun p hp => ENNReal.ofReal_le_ofReal ?_
    rw [iidLaw_unif_eq, expectedAnonymousRevenue_eq, Fin.prod_univ_two, hIio p hp]
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rcases le_or_gt p 1 with h1 | h1
    · rw [min_eq_left h1]
      have hfac : 2 / (3 * Real.sqrt 3) - p * (1 - p * p) =
          (p - 1 / Real.sqrt 3) ^ 2 * (p + 2 / Real.sqrt 3) := by
        have hsne : Real.sqrt 3 ≠ 0 := hs.ne'
        field_simp
        nlinarith [congrArg (p * ·) hs2, congrArg (p ^ 2 * ·) hs2,
          congrArg (Real.sqrt 3 * ·) hs2]
      have hnonneg : 0 ≤ (p - 1 / Real.sqrt 3) ^ 2 * (p + 2 / Real.sqrt 3) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith
    · rw [min_eq_right h1.le]; simp only [mul_one, sub_self, mul_zero]; positivity
  have hfin : anonymousPricingBenchmark (iidLaw 2 (fun _ => (1 : ℝ)) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAP_le
  have hopt_val : iidOptimalRevenue 2 (fun _ => (1 : ℝ)) 1 unif_norm = 5 / 12 := by
    have heq := integral_sum_reservePay_eq_optimal (n := 2) (hg1 := unif_norm) (r := 1 / 2)
      one_pos continuousOn_const (fun _ _ => one_pos) unif_reg
      (fun t _ ht => by rw [unif_virtual]; linarith)
      (fun t _ ht => by rw [unif_virtual]; linarith)
    have hrev := anonymousReserveRevenue_eq_ofReal_reservePay (n := 2) one_pos continuousOn_const
      (fun _ _ => one_pos) unif_norm (r := 1 / 2) (by norm_num)
    have hrec : anonymousReserveRevenue (iidLaw 2 (fun _ => (1 : ℝ)) 1) (1 / 2) =
        ENNReal.ofReal (5 / 12) := by
      rw [← ofReal_integral_reserveReceipt (iidLaw 2 (fun _ => (1 : ℝ)) 1) hfin (by norm_num),
        iidLaw_unif_eq]
      exact congrArg ENNReal.ofReal uniformTwoReserveRevenue_half
    rw [hrev] at hrec
    have hnn : 0 ≤ ∫ t, ∑ i, reservePay (1 / 2) t i
        ∂Measure.pi (iidLaw 2 (fun _ => (1 : ℝ)) 1) := by
      rw [heq]
      exact (iidOptimalRevenue_pos (n := 2) one_pos continuousOn_const (fun _ _ => one_pos)
        unif_norm unif_reg).le
    have hval := (ENNReal.ofReal_eq_ofReal_iff hnn (by norm_num)).1 hrec
    unfold iidOptimalRevenue
    rw [← heq]
    exact hval
  have hOPT : optimalSupportRevenue (iidLaw 2 (fun _ => (1 : ℝ)) 1) = 5 / 12 := by
    rw [optimalSupportRevenue_iidLaw_eq one_pos continuousOn_const (fun _ _ => one_pos)
      unif_norm unif_reg, hopt_val]
  have hAR : anonymousReserveBenchmark (iidLaw 2 (fun _ => (1 : ℝ)) 1) =
      ENNReal.ofReal (5 / 12) := by
    rw [anonymousReserveBenchmark_eq_ofReal_iidOptimal one_pos continuousOn_const
      (fun _ _ => one_pos) unif_norm unif_reg, hopt_val]
  refine ⟨hOPT, hAR, ?_⟩
  rw [hAR]
  refine hAP_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ### Standard logical axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.isSupportAdmissible_of_isFeasibleBICIR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSupportAdmissible_of_isFeasibleBICIR

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.integral_sum_pay_le_iidOptimal_of_supportAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_pay_le_iidOptimal_of_supportAdmissible

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.optimalSupportRevenue_iidLaw_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimalSupportRevenue_iidLaw_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.sum_reservePay_eq_reserveReceipt_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_reservePay_eq_reserveReceipt_of_ne

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.anonymousReserveRevenue_eq_ofReal_reservePay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveRevenue_eq_ofReal_reservePay

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.iidOptimalRevenue_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iidOptimalRevenue_pos

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.anonymousReserveBenchmark_eq_ofReal_iidOptimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveBenchmark_eq_ofReal_iidOptimal

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.iid_regular_density_optimalSupportRevenue_div_ar_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iid_regular_density_optimalSupportRevenue_div_ar_eq_one

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.iidLawIcc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iidLawIcc_zero

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.ae_forall_mem_Icc_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_forall_mem_Icc_ne

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.isSupportAdmissible_of_isFeasibleBICIRIcc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSupportAdmissible_of_isFeasibleBICIRIcc

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.integrable_virtualValue_mul_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_virtualValue_mul_Icc

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.integral_sum_pay_le_optimalIcc_of_supportAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_pay_le_optimalIcc_of_supportAdmissible

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.isFeasibleBICIRIcc_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isFeasibleBICIRIcc_reserve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.anonymousReserveRevenue_eq_ofReal_reservePay_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveRevenue_eq_ofReal_reservePay_Icc

end MathlibExtTest.GameTheory.MechanismDesign.TriangularFrontierIID
