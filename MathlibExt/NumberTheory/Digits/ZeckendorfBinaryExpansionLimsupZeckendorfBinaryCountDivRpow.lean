/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryRank
import Mathlib.Combinatorics.Colex


/-!
# Limsup of the count of binary expansions without adjacent ones

We bound the count by the golden-ratio weights of a nonadjacent binary support, using
concavity of real powers, Binet’s formula and the largest admissible integer below the bound.
The alternating-bit bounds give a sequence attaining the upper limit.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 1, Equation (1) (arXiv:2308.12872v1, Section 1).
-/

namespace MetaMathlibExt

@[expose] public section

private noncomputable abbrev gamma : ℝ := Real.logb 2 Real.goldenRatio

private theorem gamma_pos : 0 < gamma :=
  Real.logb_pos (by norm_num) Real.one_lt_goldenRatio

private theorem gamma_lt_one : gamma < 1 := by
  rw [gamma, Real.logb_lt_iff_lt_rpow (by norm_num) Real.goldenRatio_pos]
  simpa using Real.goldenRatio_lt_two

private theorem two_rpow_gamma : (2 : ℝ) ^ gamma = Real.goldenRatio := by
  exact Real.rpow_logb (by norm_num) (by norm_num) Real.goldenRatio_pos

private theorem rpow_increment {a t s p : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hts : t ≤ s) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (a + s) ^ p - s ^ p ≤ (a + t) ^ p - t ^ p := by
  rcases eq_or_lt_of_le hts with rfl | hts
  · rfl
  have hs : 0 ≤ s := ht.trans hts.le
  have hc := (Real.concaveOn_rpow hp hp').neg
  have h₁ := hc.secant_mono (a := t) ht hs (by positivity : 0 ≤ a + s)
    hts.ne' (by linarith : a + s ≠ t) (by linarith : s ≤ a + s)
  have h₂ := hc.secant_mono (a := a + s) (by positivity : 0 ≤ a + s) ht
    (by positivity : 0 ≤ a + t) (by linarith : t ≠ a + s)
    (by linarith : a + t ≠ a + s) (by linarith : t ≤ a + t)
  simp only [Pi.neg_apply, neg_sub_neg] at h₁ h₂
  have hm : (t ^ p - (a + s) ^ p) / (a + s - t) =
      ((a + s) ^ p - t ^ p) / (t - (a + s)) := by
    rw [show t - (a + s) = -(a + s - t) by ring, div_neg]
    ring
  rw [← hm] at h₂
  have hh := h₁.trans h₂
  have he : ((a + s) ^ p - (a + t) ^ p) / (a + t - (a + s)) =
      ((a + t) ^ p - (a + s) ^ p) / (s - t) := by
    rw [show a + t - (a + s) = -(s - t) by ring, div_neg]
    ring
  rw [he] at hh
  have := (div_le_div_iff_of_pos_right (sub_pos.mpr hts)).mp hh
  linarith

private theorem lacunary_step {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (ht' : t ≤ a / 3) :
    Real.goldenRatio * a ^ gamma + (3 : ℝ) ^ gamma * t ^ gamma ≤
      (3 : ℝ) ^ gamma * (a + t) ^ gamma := by
  have h := rpow_increment ha ht ht' gamma_pos.le gamma_lt_one.le
  have hfour : (4 : ℝ) ^ gamma = Real.goldenRatio ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
      two_rpow_gamma, pow_two]
  have hc : (3 : ℝ) ^ gamma * (a / 3) ^ gamma = a ^ gamma := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), show (3 : ℝ) * (a / 3) = a by ring]
  have he : (3 : ℝ) ^ gamma * ((a + a / 3) ^ gamma - (a / 3) ^ gamma) =
      Real.goldenRatio * a ^ gamma := by
    rw [show a + a / 3 = 4 * (a / 3) by ring,
      Real.mul_rpow (by norm_num) (by positivity), hfour, Real.goldenRatio_sq]
    calc
      _ = Real.goldenRatio * ((3 : ℝ) ^ gamma * (a / 3) ^ gamma) := by ring
      _ = _ := by rw [hc]
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (x := (3 : ℝ)) (by norm_num) gamma)
  rw [he] at hmul
  linarith

private theorem binary_sum_bound (s : Finset ℕ) (n : ℕ)
    (hgap : ∀ i ∈ s, i + 1 ∉ s) (hbound : ∀ i ∈ s, i < n) :
    3 * (∑ i ∈ s, (2 : ℝ) ^ i) ≤ 2 ^ (n + 1) - 1 := by
  have hd : Disjoint s (s.image (· + 1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
    exact hgap j hj hi
  have hsub : s ∪ s.image (· + 1) ⊆ Finset.range (n + 1) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_range.mpr ((hbound i hi).trans (Nat.lt_succ_self _))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.add_lt_add_right (hbound j hj) 1)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity :
    ∀ i ∈ Finset.range (n + 1), i ∉ s ∪ s.image (· + 1) → 0 ≤ (2 : ℝ) ^ i)
  rw [Finset.sum_union hd, Finset.sum_image (s := s) (g := fun i : ℕ => i + 1)
    (by intro x _ y _ hxy; exact Nat.add_right_cancel hxy), geom_sum_eq (by norm_num)] at h
  simp only [pow_succ, ← Finset.sum_mul] at h
  norm_num at h
  simp only [pow_succ]
  linarith

private theorem pow_two_rpow (n : ℕ) : ((2 : ℝ) ^ n) ^ gamma = Real.goldenRatio ^ n := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
    two_rpow_gamma]

private theorem nonadjacent_power_sum_bound (s : Finset ℕ)
    (hgap : ∀ i ∈ s, i + 1 ∉ s) :
    Real.goldenRatio * (∑ i ∈ s, Real.goldenRatio ^ i) ≤
      (3 : ℝ) ^ gamma * (∑ i ∈ s, (2 : ℝ) ^ i) ^ gamma := by
  induction s using Finset.induction_on_max with
  | empty => simp [Real.zero_rpow gamma_pos.ne']
  | insert a s hlt ih =>
    have hgap' : ∀ i ∈ s, i + 1 ∉ s :=
      fun i hi hj => hgap i (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj)
    have ha : a ∉ s := fun hi => (hlt a hi).false
    have hb : 3 * (∑ i ∈ s, (2 : ℝ) ^ i) ≤ 2 ^ a := by
      by_cases hzero : a = 0
      · have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
          have := hlt i hi
          omega
        simp [hs, hzero]
      · have hapos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr hzero
        have hsmall : ∀ i ∈ s, i < a - 1 := by
          intro i hi
          have hh := hlt i hi
          have hne : i + 1 ≠ a := by
            intro heq
            exact hgap i (Finset.mem_insert_of_mem hi) (heq ▸ Finset.mem_insert_self a s)
          omega
        have hh := binary_sum_bound s (a - 1) hgap' hsmall
        rw [Nat.sub_add_cancel hapos] at hh
        linarith
    have ht : 0 ≤ ∑ i ∈ s, (2 : ℝ) ^ i := Finset.sum_nonneg fun _ _ => by positivity
    have hh := lacunary_step (a := (2 : ℝ) ^ a) (by positivity) ht (by linarith)
    rw [pow_two_rpow] at hh
    have hi := ih hgap'
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [Real.goldenRatio_pos]

private theorem fib_sum_bound (s : Finset ℕ) :
    (∑ i ∈ s, (Nat.fib (i + 2) : ℝ)) ≤
      Real.goldenRatio ^ 2 / Real.sqrt 5 * (∑ i ∈ s, Real.goldenRatio ^ i) + 1 := by
  let q := -Real.goldenConj
  have hq : 0 ≤ q := neg_nonneg.mpr Real.goldenConj_neg.le
  have hq2 : q ^ 2 = 1 - q := by
    simpa only [q, neg_sq, sub_neg_eq_add, add_comm] using Real.goldenConj_sq
  have hsqrt : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have herror : ∑ i ∈ s, q ^ (i + 2) ≤ 1 := by
    let n := s.sup id + 1
    have hsub : s ⊆ Finset.range n := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => pow_nonneg hq (i + 2))
    have hgeom := geom_sum_mul q n
    have hpow : 0 ≤ q ^ n := pow_nonneg hq n
    have heq : ∑ i ∈ Finset.range n, q ^ (i + 2) =
        (∑ i ∈ Finset.range n, q ^ i) * q ^ 2 := by
      simp only [pow_add, Finset.sum_mul]
    rw [heq, hq2] at hh
    nlinarith
  have hterm (i : ℕ) : (Nat.fib (i + 2) : ℝ) ≤
      Real.goldenRatio ^ (i + 2) / Real.sqrt 5 + q ^ (i + 2) / Real.sqrt 5 := by
    rw [← add_div, Real.coe_fib_eq]
    apply div_le_div_of_nonneg_right _ hsqrt.le
    have h := neg_le_abs (Real.goldenConj ^ (i + 2))
    simpa only [q, abs_pow, abs_of_neg Real.goldenConj_neg, sub_eq_add_neg, add_comm] using
      add_le_add_left h (Real.goldenRatio ^ (i + 2))
  have hmain : (∑ i ∈ s, Real.goldenRatio ^ (i + 2)) / Real.sqrt 5 =
      Real.goldenRatio ^ 2 / Real.sqrt 5 * (∑ i ∈ s, Real.goldenRatio ^ i) := by
    simp only [pow_add, ← Finset.sum_mul]
    ring
  have herr : (∑ i ∈ s, q ^ (i + 2)) / Real.sqrt 5 ≤ 1 := by
    apply (div_le_one hsqrt).mpr
    have hone : 1 ≤ Real.sqrt 5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    exact herror.trans hone
  calc
    (∑ i ∈ s, (Nat.fib (i + 2) : ℝ)) ≤
        ∑ i ∈ s, (Real.goldenRatio ^ (i + 2) / Real.sqrt 5 + q ^ (i + 2) / Real.sqrt 5) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = Real.goldenRatio ^ 2 / Real.sqrt 5 * (∑ i ∈ s, Real.goldenRatio ^ i) +
        (∑ i ∈ s, q ^ (i + 2)) / Real.sqrt 5 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hmain]
    _ ≤ _ := add_le_add_right herr _

private theorem count_at_nat (m : ℕ) :
    {n : ℕ | (n : ℝ) < (m : ℝ) ∧ n &&& (n >>> 1) = 0}.ncard =
      ((Finset.range m).filter (fun n => n &&& (n >>> 1) = 0)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp

private theorem rank_nonadjacent (s : Finset ℕ) (hgap : ∀ i ∈ s, i + 1 ∉ s) :
    ((Finset.range (∑ i ∈ s, 2 ^ i)).filter (fun n => n &&& (n >>> 1) = 0)).card =
      ∑ i ∈ s, Nat.fib (i + 2) := by
  have hJ : s.filter (fun j => j + 1 ∈ s) = ∅ :=
    Finset.filter_eq_empty_iff.mpr hgap
  simpa [hJ] using card_zeckendorfBinary_lt_sum_two_pow s

private def alternatingSupport (k : ℕ) : Finset ℕ := (Finset.range k).image (2 * ·)

private theorem alternatingSupport_gap (k : ℕ) :
    ∀ i ∈ alternatingSupport k, i + 1 ∉ alternatingSupport k := by
  intro i hi hj
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
  omega

private theorem alternating_fib_sum (k : ℕ) :
    (∑ i ∈ Finset.range k, Nat.fib (2 * i + 2)) + 1 = Nat.fib (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hrec := Nat.fib_add_two (n := 2 * k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, hrec,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    omega

private theorem bitIndices_gap_of_land_zero {m : ℕ} (hm : m &&& (m >>> 1) = 0) :
    ∀ i ∈ m.bitIndices.toFinset, i + 1 ∉ m.bitIndices.toFinset := by
  intro i hi hj
  simp only [List.mem_toFinset, Nat.mem_bitIndices] at hi hj
  have h := congrArg (fun n : ℕ => n.testBit i) hm
  simp [Nat.testBit_shiftRight, Nat.add_comm, hi, hj] at h

private theorem real_count_rank (x : ℝ) (hx : 0 < x) :
    ∃ m : ℕ, (m : ℝ) < x ∧ m &&& (m >>> 1) = 0 ∧
      {n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard =
        (∑ i ∈ m.bitIndices.toFinset, Nat.fib (i + 2)) + 1 := by
  let F := (Finset.range ⌈x⌉₊).filter (fun n => n &&& (n >>> 1) = 0)
  have hF : F.Nonempty := ⟨0, by simp [F, Nat.ceil_pos.mpr hx]⟩
  let m := F.max' hF
  have hm : m ∈ F := Finset.max'_mem _ hF
  have hmx : (m : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  have hmb : m &&& (m >>> 1) = 0 := (Finset.mem_filter.mp hm).2
  have hset : {n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0} = (F : Set ℕ) := by
    ext n
    simp [F, Nat.lt_ceil]
  have heq : F = insert m ((Finset.range m).filter (fun n => n &&& (n >>> 1) = 0)) := by
    ext n
    constructor
    · intro hn
      have hnm : n ≤ m := Finset.le_max' F n hn
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hn).2⟩)
    · intro hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact hm
      · obtain ⟨hn, hb⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((Finset.mem_range.mp hn).trans (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)), hb⟩
  refine ⟨m, hmx, hmb, ?_⟩
  rw [hset, Set.ncard_coe_finset, heq, Finset.card_insert_of_notMem (by simp)]
  have hr := rank_nonadjacent m.bitIndices.toFinset (bitIndices_gap_of_land_zero hmb)
  rw [Finset.sum_toFinset_bitIndices_two_pow] at hr
  rw [hr]

private noncomputable abbrev limitConstant : ℝ :=
  (3 : ℝ) ^ gamma * (Real.goldenRatio + 2) / 5

private theorem limitConstant_pos : 0 < limitConstant := by
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) gamma)
    (by linarith [Real.goldenRatio_pos])) (by norm_num)

private theorem limitConstant_eq :
    limitConstant = (3 : ℝ) ^ gamma * Real.goldenRatio / Real.sqrt 5 := by
  have hs : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hphi : (Real.goldenRatio + 2) / 5 = Real.goldenRatio / Real.sqrt 5 := by
    rw [Real.goldenRatio]
    field_simp
    nlinarith
  dsimp [limitConstant]
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, hphi]
  ring

private theorem real_count_bound (x : ℝ) (hx : 0 < x) :
    ({n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) ≤
      limitConstant * x ^ gamma + 2 := by
  obtain ⟨m, hmx, hmb, hr⟩ := real_count_rank x hx
  have hg := bitIndices_gap_of_land_zero hmb
  have hb := fib_sum_bound m.bitIndices.toFinset
  have hw := nonadjacent_power_sum_bound m.bitIndices.toFinset hg
  have hs : ∑ i ∈ m.bitIndices.toFinset, (2 : ℝ) ^ i = (m : ℝ) := by
    exact_mod_cast Finset.sum_toFinset_bitIndices_two_pow m
  rw [hs] at hw
  have hsqrt : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hw (div_nonneg Real.goldenRatio_pos.le hsqrt.le)
  have hh : Real.goldenRatio ^ 2 / Real.sqrt 5 *
      (∑ i ∈ m.bitIndices.toFinset, Real.goldenRatio ^ i) ≤ limitConstant * (m : ℝ) ^ gamma := by
    rw [limitConstant_eq]
    convert hm using 1 <;> ring
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg m) hmx.le gamma_pos.le
  have hp' := mul_le_mul_of_nonneg_left hp limitConstant_pos.le
  rw [hr, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  linarith

private noncomputable def normalizedCount (x : ℝ) : ℝ :=
  ({n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) / x ^ gamma

private theorem normalizedCount_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ normalizedCount x :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le gamma)

private theorem normalizedCount_le {x : ℝ} (hx : 0 < x) :
    normalizedCount x ≤ limitConstant + 2 / x ^ gamma := by
  have hden := (Real.rpow_pos_of_pos hx gamma).ne'
  calc
    normalizedCount x ≤ (limitConstant * x ^ gamma + 2) / x ^ gamma :=
      div_le_div_of_nonneg_right (real_count_bound x hx) (Real.rpow_nonneg hx.le gamma)
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hden]

private theorem upper_envelope_tendsto :
    Filter.Tendsto (fun x : ℝ => limitConstant + 2 / x ^ gamma) Filter.atTop
      (nhds limitConstant) := by
  have h : Filter.Tendsto (fun x : ℝ => 2 / x ^ gamma) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop gamma_pos)
  simpa using h.const_add limitConstant

private theorem normalizedCount_bounded :
    Filter.atTop.IsBoundedUnder (· ≤ ·) normalizedCount := by
  apply Filter.isBoundedUnder_of_eventually_le (a := limitConstant + 1)
  have h := upper_envelope_tendsto.eventually
    (gt_mem_nhds (by linarith : limitConstant < limitConstant + 1))
  filter_upwards [h, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx'
  exact (normalizedCount_le hx').trans hx.le

private theorem normalizedCount_limsup_le :
    Filter.limsup normalizedCount Filter.atTop ≤ limitConstant := by
  have hcb : Filter.atTop.IsCoboundedUnder (· ≤ ·) normalizedCount :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx => normalizedCount_nonneg hx)
  have hb : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun x : ℝ => limitConstant + 2 / x ^ gamma) := by
    apply Filter.isBoundedUnder_of_eventually_le (a := limitConstant + 1)
    exact (upper_envelope_tendsto.eventually
      (gt_mem_nhds (by linarith : limitConstant < limitConstant + 1))).mono fun _ h => h.le
  rw [← upper_envelope_tendsto.limsup_eq]
  exact Filter.limsup_le_limsup
    ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun _ hx => normalizedCount_le hx) hcb hb

private def alternatingBound (k : ℕ) : ℕ := ∑ i ∈ alternatingSupport k, 2 ^ i

private theorem alternatingBound_cast (k : ℕ) :
    (alternatingBound k : ℝ) = ((4 : ℝ) ^ k - 1) / 3 := by
  simp only [alternatingBound, alternatingSupport, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_image (g := fun i : ℕ => 2 * i) (by intro x _ y _ h; dsimp at h; omega)]
  simp only [pow_mul]
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [geom_sum_eq (by norm_num)]
  norm_num

private theorem alternatingCount (k : ℕ) :
    {n : ℕ | (n : ℝ) < (alternatingBound k : ℝ) ∧ n &&& (n >>> 1) = 0}.ncard + 1 =
      Nat.fib (2 * k + 1) := by
  rw [count_at_nat]
  change ((Finset.range (∑ i ∈ alternatingSupport k, 2 ^ i)).filter
    (fun n => n &&& (n >>> 1) = 0)).card + 1 = _
  rw [rank_nonadjacent _ (alternatingSupport_gap k)]
  simp only [alternatingSupport]
  rw [Finset.sum_image (g := fun i : ℕ => 2 * i) (by intro x _ y _ h; dsimp at h; omega)]
  exact alternating_fib_sum k

private theorem alternatingBound_pos {k : ℕ} (hk : 0 < k) : 0 < alternatingBound k := by
  have hzero : 0 ∈ alternatingSupport k :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩
  have hh := Finset.single_le_sum (fun i _ => Nat.zero_le (2 ^ i)) hzero
  simpa only [alternatingBound, pow_zero] using (Nat.zero_lt_one.trans_le hh)

private theorem alternatingBound_tendsto :
    Filter.Tendsto (fun k : ℕ => (alternatingBound k : ℝ)) Filter.atTop Filter.atTop := by
  have hbound (k : ℕ) : k ≤ alternatingBound k := by
    simp only [alternatingBound, alternatingSupport]
    rw [Finset.sum_image (g := fun i : ℕ => 2 * i) (by intro x _ y _ h; dsimp at h; omega)]
    calc
      k = ∑ i ∈ Finset.range k, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ (by norm_num)
  exact Filter.tendsto_atTop_mono (fun k => by exact_mod_cast hbound k) tendsto_natCast_atTop_atTop

private theorem alternating_fib_scaled (k : ℕ) :
    (Nat.fib (2 * k + 1) : ℝ) / Real.goldenRatio ^ (2 * k) =
      (Real.goldenRatio - Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ (2 * k)) /
        Real.sqrt 5 := by
  have ha := Real.goldenRatio_ne_zero
  have hc : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  rw [Real.coe_fib_eq, pow_succ, pow_succ]
  generalize Real.goldenRatio = a at ha ⊢
  generalize Real.goldenConj = b
  generalize Real.sqrt 5 = c at hc ⊢
  rw [div_pow]
  field_simp

private theorem alternating_count_scaled (k : ℕ) :
    ({n : ℕ | (n : ℝ) < (alternatingBound k : ℝ) ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) /
        Real.goldenRatio ^ (2 * k) =
      (Real.goldenRatio - Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ (2 * k)) /
        Real.sqrt 5 - (1 / Real.goldenRatio ^ 2) ^ k := by
  have hc : ({n : ℕ | (n : ℝ) < (alternatingBound k : ℝ) ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) + 1 =
      (Nat.fib (2 * k + 1) : ℝ) := by exact_mod_cast alternatingCount k
  rw [← alternating_fib_scaled, div_pow (1 : ℝ) (Real.goldenRatio ^ 2) k, one_pow, ← pow_mul]
  have hpow : (Real.goldenRatio ^ (2 * k)) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  generalize Real.goldenRatio ^ (2 * k) = a at hpow ⊢
  field_simp
  nlinarith

private theorem alternating_denominator_scaled (k : ℕ) :
    (alternatingBound k : ℝ) ^ gamma / Real.goldenRatio ^ (2 * k) =
      ((1 - (1 / 4 : ℝ) ^ k) / 3) ^ gamma := by
  have hp : ((4 : ℝ) ^ k) ^ gamma = Real.goldenRatio ^ (2 * k) := by
    rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num, pow_two_rpow]
  rw [← hp, ← Real.div_rpow (Nat.cast_nonneg _) (by positivity)]
  congr 1
  rw [alternatingBound_cast, div_pow, one_pow]
  have hpow : (4 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

private theorem alternatingNormalized_tendsto :
    Filter.Tendsto (fun k : ℕ => normalizedCount (alternatingBound k : ℝ)) Filter.atTop
      (nhds limitConstant) := by
  have heven : Filter.Tendsto (fun k : ℕ => 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => by dsimp; omega) Filter.tendsto_id
  have hq : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_pos Real.goldenRatio_pos, div_lt_one Real.goldenRatio_pos]
    exact (abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩).trans
      Real.one_lt_goldenRatio
  have hqLimit := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp heven
  have hsmall : |1 / Real.goldenRatio ^ 2| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
  have hsmallLimit := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hsmall
  have hnum : Filter.Tendsto (fun k : ℕ =>
      ({n : ℕ | (n : ℝ) < (alternatingBound k : ℝ) ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) /
        Real.goldenRatio ^ (2 * k)) Filter.atTop (nhds (Real.goldenRatio / Real.sqrt 5)) := by
    simp_rw [alternating_count_scaled]
    simpa using ((tendsto_const_nhds.sub (hqLimit.const_mul Real.goldenConj)).div_const
      (Real.sqrt 5)).sub hsmallLimit
  have hquarter := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 4 : ℝ)| < 1)
  have hden : Filter.Tendsto (fun k : ℕ =>
      (alternatingBound k : ℝ) ^ gamma / Real.goldenRatio ^ (2 * k)) Filter.atTop
      (nhds ((1 / 3 : ℝ) ^ gamma)) := by
    simp_rw [alternating_denominator_scaled]
    convert ((tendsto_const_nhds.sub hquarter).div_const 3).rpow_const (Or.inr gamma_pos.le) using 1
    norm_num
  have hc : (Real.goldenRatio / Real.sqrt 5) / (1 / 3 : ℝ) ^ gamma = limitConstant := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, div_div_eq_mul_div, div_one,
      limitConstant_eq]
    ring
  have ht := hnum.div hden (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3) gamma).ne'
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  have hs : Real.goldenRatio ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hm : (alternatingBound k : ℝ) ^ gamma ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast alternatingBound_pos hk) gamma).ne'
  dsimp [normalizedCount]
  field_simp

private theorem normalizedCount_le_limsup :
    limitConstant ≤ Filter.limsup normalizedCount Filter.atTop := by
  have hcb : (Filter.map (fun k : ℕ => (alternatingBound k : ℝ)) Filter.atTop).IsCoboundedUnder
      (· ≤ ·) normalizedCount := by
    apply Filter.isCoboundedUnder_le_of_eventually_le _ (x := 0)
    change ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ normalizedCount (alternatingBound k : ℝ)
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    exact normalizedCount_nonneg (by exact_mod_cast alternatingBound_pos hk)
  calc
    limitConstant = Filter.limsup (fun k : ℕ => normalizedCount (alternatingBound k : ℝ))
        Filter.atTop := alternatingNormalized_tendsto.limsup_eq.symm
    _ ≤ _ := alternatingBound_tendsto.limsup_comp_le_limsup hcb normalizedCount_bounded

/-- **Limsup of the count of binary expansions without adjacent ones.** For real $x$ let $z(x)$
be the number of natural numbers $n < x$ (including $0$) whose binary expansion has no two
adjacent $1$s, let $\varphi$ be the golden ratio and let $\gamma = \log_2 \varphi$. Then
$\limsup_{x \to \infty} z(x) / x^{\gamma} = 3^{\gamma} (\varphi + 2) / 5$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 1, Equation (1) (`integers-2025-A25-thm-1`; arXiv:2308.12872v1, Section 1). -/
public theorem limsup_zeckendorfBinaryCount_div_rpow :
    Filter.limsup (fun x : ℝ =>
      ({n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) /
        x ^ Real.logb 2 Real.goldenRatio) Filter.atTop =
      3 ^ Real.logb 2 Real.goldenRatio * (Real.goldenRatio + 2) / 5
    := by
  change Filter.limsup normalizedCount Filter.atTop = limitConstant
  exact le_antisymm normalizedCount_limsup_le normalizedCount_le_limsup

end

end MetaMathlibExt
