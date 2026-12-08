/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.ShiftedFloorThresholdCounts
import MathlibExt.Analysis.ScalarCalculus
import MathlibExt.NumberTheory.AlternatingReciprocalIntegral
import MathlibExt.NumberTheory.AlternatingSumFloorDiv

/-!
# Integral asymptotics for shifted floor residue counts

The shifted floor residue counts are compared with their integral main terms under
`m ≥ 1`, `0 ≤ α < 1`, `0 ≤ ν < 1`, `n ≥ 1`, and `ν ≤ n * α`. Threshold counts give a
finite paired floor sum for residues `2 ≤ r ≤ m`. The explicit estimate from
`MathlibExt/NumberTheory/AlternatingSumFloorDiv.lean` bounds the filtered alternating floor
sum by its finite reciprocal main term with error at most `6 * √n`. The alternating-series
tail bound connects this main term to the paired reciprocal integral, giving error at most
`7 * √n`. Summing all residue counts and integrals gives the residue-one correction and
an error at most `7 * m * √n`.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Theorem 37 (`jis-2024-24.2.5-thm-37`).
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology

private theorem residue_iff (q : ℤ) (n r m : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n)
    (hr : 1 ≤ r) (hrm : r ≤ m) :
    q ≡ r [ZMOD m] ↔ ∃ i ∈ Finset.range (n + 1), q = r + (m : ℤ) * i := by
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast hr.trans hrm
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hrm' : (r : ℤ) ≤ m := by exact_mod_cast hrm
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h.symm
    have ht0 : 0 ≤ t := by
      by_contra hn
      have ht1 : t ≤ -1 := by omega
      have hmul : (m : ℤ) * t ≤ -(m : ℤ) := by
        simpa using mul_le_mul_of_nonneg_left ht1 (by omega : (0 : ℤ) ≤ m)
      omega
    have hmul : t ≤ (m : ℤ) * t := by nlinarith
    have htn : t ≤ n := by omega
    refine ⟨t.toNat, Finset.mem_range.mpr ?_, ?_⟩
    · have htcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
      have hi : t.toNat ≤ n := by exact_mod_cast (htcast.trans_le htn)
      omega
    · simpa only [Int.toNat_of_nonneg ht0] using ht
  · rintro ⟨i, _, hi⟩
    exact (Int.modEq_iff_add_fac.mpr ⟨i, hi⟩).symm

private theorem quotient_upper (n d : ℕ) (α ν : ℝ) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hα : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ ≤ (n : ℤ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnum : 0 ≤ (n : ℝ) - ν := by linarith
  have hdiv : ((n : ℝ) - ν) / d ≤ n := by
    calc
      _ ≤ ((n : ℝ) - ν) / 1 := div_le_div_of_nonneg_left hnum one_pos hd'
      _ ≤ n := by simpa using sub_le_self (n : ℝ) hν₀
  have hlt : ((n : ℝ) - ν) / d + α < (n : ℤ) + 1 := by
    push_cast
    linarith
  have hf : ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ < (n : ℤ) + 1 :=
    Int.floor_lt.mpr (by simpa using hlt)
  omega

open scoped Classical in
private theorem exact_card (n t : ℕ) (α ν : ℝ) (ht : 2 ≤ t)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hν : ν ≤ n * α) :
    (((Finset.Icc 1 n).filter
      (fun d : ℕ => ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = t)).card : ℤ) =
      ⌊((n : ℝ) - ν) / (t - α)⌋ - ⌊((n : ℝ) - ν) / ((t : ℝ) + 1 - α)⌋ := by
  let S := (Finset.Icc 1 n).filter
    (fun d : ℕ => (t : ℤ) ≤ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋)
  have he : S.filter (fun d : ℕ => ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = t) =
      (Finset.Icc 1 n).filter (fun d : ℕ => ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = t) := by
    ext d
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, _⟩, he⟩
      exact ⟨hd, he⟩
    · rintro ⟨hd, he⟩
      exact ⟨⟨hd, by omega⟩, he⟩
  have hn : S.filter (fun d : ℕ => ¬ ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = t) =
      (Finset.Icc 1 n).filter (fun d : ℕ => ((t + 1 : ℕ) : ℤ) ≤
        ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋) := by
    ext d
    simp only [S, Finset.mem_filter, Nat.cast_add, Nat.cast_one]
    constructor
    · rintro ⟨⟨hd, hle⟩, hne⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, hlt⟩
      exact ⟨⟨hd, by omega⟩, by omega⟩
  have h := Finset.card_filter_add_card_filter_not (s := S)
    (fun d : ℕ => ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋ = t)
  rw [he, hn] at h
  have hc := congrArg (fun k : ℕ => (k : ℤ)) h
  have htails := (shifted_floor_sequence_card_ge n α ν hα₀ hα₁ hν₀ hν₁ hν).2
  dsimp only [S] at hc
  rw [Nat.cast_add] at hc
  rw [htails t ht, htails (t + 1) (by omega)] at hc
  push_cast at hc
  omega

open scoped Classical in
private theorem residue_count_sum (n r m : ℕ) (α ν : ℝ) (hn : 1 ≤ n)
    (hr : 2 ≤ r) (hrm : r ≤ m)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hν : ν ≤ n * α) :
    (shiftedFloorResidueCount n α ν r m : ℤ) =
      ∑ i ∈ Finset.range (n + 1),
        (⌊((n : ℝ) - ν) / ((r : ℝ) + m * i - α)⌋ -
          ⌊((n : ℝ) - ν) / ((r : ℝ) + 1 + m * i - α)⌋) := by
  let q : ℕ → ℤ := fun d => ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋
  let T : ℕ → Finset ℕ := fun i =>
    (Finset.Icc 1 n).filter (fun d => q d = r + (m : ℤ) * i)
  have hge := (shifted_floor_sequence_card_ge n α ν hα₀ hα₁ hν₀ hν₁ hν).1
  have hfilter : (Finset.Icc 1 n).filter (fun d => (1 : ℤ) ≤ q d) =
      Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    simpa only [Nat.card_Icc, Nat.add_sub_cancel, q, hge] using le_rfl (a := n)
  have hq (d : ℕ) (hd : d ∈ Finset.Icc 1 n) : 1 ≤ q d ∧ q d ≤ n := by
    constructor
    · have hd' : d ∈ (Finset.Icc 1 n).filter (fun d => (1 : ℤ) ≤ q d) := by
        rwa [hfilter]
      exact (Finset.mem_filter.mp hd').2
    · exact quotient_upper n d α ν hn (Finset.mem_Icc.mp hd).1 hα₁ hν₀ hν₁
  have he : (Finset.range (n + 1)).biUnion T =
      (Finset.Icc 1 n).filter (fun d => q d ≡ r [ZMOD m]) := by
    ext d
    simp only [Finset.mem_biUnion, T, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hd, he⟩
      exact ⟨hd, (residue_iff (q d) n r m (hq d hd).1 (hq d hd).2
        (by omega) hrm).mpr ⟨i, hi, he⟩⟩
    · rintro ⟨hd, he⟩
      obtain ⟨i, hi, he⟩ := (residue_iff (q d) n r m (hq d hd).1 (hq d hd).2
        (by omega) hrm).mp he
      exact ⟨i, hi, hd, he⟩
  have hdis : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro d hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hm : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmne : (m : ℤ) ≠ 0 := hm.ne'
    have hc : (m : ℤ) * i = m * j := by omega
    have heq : i = j := by exact_mod_cast (mul_left_cancel₀ hmne hc)
    exact hij heq
  have hc := Finset.card_biUnion hdis
  rw [he] at hc
  change shiftedFloorResidueCount n α ν r m = ∑ i ∈ Finset.range (n + 1), (T i).card at hc
  rw [hc, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ht : 2 ≤ r + m * i := by omega
  have hh := exact_card n (r + m * i) α ν ht hα₀ hα₁ hν₀ hν₁ hν
  simpa only [T, q, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_right_comm] using hh

private theorem pair_sum_eq (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (g (2 * i) - g (2 * i + 1)) =
      ∑ j ∈ Finset.range (2 * N), (-1) ^ j * g j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have he : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [he, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    simp only [pow_mul, pow_succ]
    ring

private theorem pair_sum_bound (g : ℕ → ℝ) (hg : Antitone g) (hg0 : ∀ i, 0 ≤ g i)
    (N : ℕ) :
    ∑ i ∈ Finset.range N, (g (2 * i) - g (2 * i + 1)) ∈ Set.Icc 0 (g 0) := by
  rw [pair_sum_eq]
  exact MetaMathlibExt.AlternatingSumFloorDiv.sum_range_neg_one_pow_mul_mem_Icc hg hg0 _

private theorem pair_summable (g : ℕ → ℝ) (hg : Antitone g) (hg0 : ∀ i, 0 ≤ g i) :
    Summable (fun i => g (2 * i) - g (2 * i + 1)) := by
  apply summable_of_sum_range_le
  · intro i
    exact sub_nonneg.mpr (hg (by omega))
  · intro N
    exact (pair_sum_bound g hg hg0 N).2

private theorem pair_series_error (g : ℕ → ℝ) (hg : Antitone g)
    (hg0 : ∀ i, 0 ≤ g i) (M : ℕ) :
    |(∑' i : ℕ, (g (2 * i) - g (2 * i + 1))) -
      ∑ k ∈ Finset.range M, (-1) ^ k * g k| ≤ g M := by
  have hlim := (pair_summable g hg hg0).tendsto_sum_tsum_nat
  simp_rw [pair_sum_eq] at hlim
  apply le_of_tendsto ((hlim.sub_const _).abs)
  filter_upwards [eventually_ge_atTop M] with N hN
  have hMN : M ≤ 2 * N := by omega
  have htail := AlternatingSumFloorDiv.abs_sum_Ico_neg_one_pow_mul_le hg hg0 M (2 * N)
  rwa [Finset.sum_Ico_eq_sub _ hMN] at htail

private theorem residue_integral_error (n r m : ℕ) (α ν : ℝ) (hn : 1 ≤ n)
    (hr : 2 ≤ r) (hrm : r ≤ m)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hν : ν ≤ n * α) :
    |(shiftedFloorResidueCount n α ν r m : ℝ) -
      n * ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((r : ℝ) - 1 - α) / (1 - x ^ m)| ≤
        7 * Real.sqrt n := by
  let b : ℕ → ℝ := fun k => r + (k : ℝ) + ((m : ℝ) - 2) * (k / 2 : ℕ) - α
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hr.trans hrm
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have heven (i : ℕ) : b (2 * i) = (r : ℝ) + m * i - α := by
    have hd : 2 * i / 2 = i := by omega
    dsimp only [b]
    rw [hd]
    push_cast
    ring
  have hodd (i : ℕ) : b (2 * i + 1) = (r : ℝ) + 1 + m * i - α := by
    have hd : (2 * i + 1) / 2 = i := by omega
    dsimp only [b]
    rw [hd]
    push_cast
    ring
  have hb : Monotone b := by
    intro i j hij
    have hc : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hd : (i / 2 : ℕ) ≤ j / 2 := Nat.div_le_div_right hij
    have hd' : ((i / 2 : ℕ) : ℝ) ≤ (j / 2 : ℕ) := by exact_mod_cast hd
    have hmul := mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hm)
    dsimp only [b]
    linarith
  have hb₁ : ∀ k, 1 ≤ b k := by
    intro k
    have hk := Nat.cast_nonneg (α := ℝ) k
    have hmul : 0 ≤ ((m : ℝ) - 2) * (k / 2 : ℕ) :=
      mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg _)
    dsimp only [b]
    linarith
  have hbk : ∀ k : ℕ, (k : ℝ) ≤ b k := by
    intro k
    have hmul : 0 ≤ ((m : ℝ) - 2) * (k / 2 : ℕ) :=
      mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg _)
    dsimp only [b]
    linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ (n : ℝ) - ν := by linarith
  have hbpos : ∀ k, 0 < b k := fun k => one_pos.trans_le (hb₁ k)
  let M : ℕ := ⌊(n : ℝ) - ν⌋₊ + 1
  have hMle : M ≤ n + 1 := by
    have h := (Nat.floor_le hx).trans (sub_le_self (n : ℝ) hν₀)
    have h' : ⌊(n : ℝ) - ν⌋₊ ≤ n := by exact_mod_cast h
    omega
  have hnM : n ≤ M := by
    have h : (n : ℝ) < (M : ℝ) + 1 := by
      dsimp only [M]
      push_cast
      linarith [Nat.lt_floor_add_one ((n : ℝ) - ν)]
    have h' : n < M + 1 := by exact_mod_cast h
    omega
  have hS : (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ n - ν) =
      Finset.range M := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hk⟩
      have h := Nat.le_floor hk
      dsimp only [M]
      omega
    · intro hk
      have hk' : k ≤ ⌊(n : ℝ) - ν⌋₊ := by dsimp only [M] at hk; omega
      exact ⟨by omega, (Nat.le_floor_iff hx).mp hk'⟩
  have hzero (k : ℕ) (hk : M ≤ k) : ⌊((n : ℝ) - ν) / b k⌋ = 0 := by
    have hk' : (n : ℝ) - ν < k := by
      have h := Nat.lt_floor_add_one ((n : ℝ) - ν)
      have hMk : (M : ℝ) ≤ k := by exact_mod_cast hk
      have hM : (n : ℝ) - ν < M := by
        simpa only [M, Nat.cast_add, Nat.cast_one] using h
      exact hM.trans_le hMk
    apply Int.floor_eq_zero_iff.mpr
    exact ⟨div_nonneg hx (hbpos k).le,
      (div_lt_one (hbpos k)).mpr (hk'.trans_le (hbk k))⟩
  have hfloor : (∑ i ∈ Finset.range (n + 1),
      ((⌊((n : ℝ) - ν) / b (2 * i)⌋ : ℝ) -
        (⌊((n : ℝ) - ν) / b (2 * i + 1)⌋ : ℝ))) =
      ∑ k ∈ Finset.range M, (⌊((n : ℝ) - ν) / b k⌋ : ℝ) * (-1) ^ k := by
    rw [pair_sum_eq (fun k => (⌊((n : ℝ) - ν) / b k⌋ : ℝ))]
    have hcomm (k : ℕ) : (⌊((n : ℝ) - ν) / b k⌋ : ℝ) * (-1) ^ k =
        (-1) ^ k * (⌊((n : ℝ) - ν) / b k⌋ : ℝ) := mul_comm _ _
    simp_rw [hcomm]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : M ≤ 2 * (n + 1)))
    intro k _ hk
    rw [hzero k (by simpa only [Finset.mem_range, not_lt] using hk)]
    simp
  have h := AlternatingSumFloorDiv.abs_sub_le_six_mul_sqrt hν₀ hν₁ hb hb₁ hbk hn
  rw [hS, ← hfloor] at h
  let g : ℕ → ℝ := fun k => 1 / b k
  have hg : Antitone g := fun i j hij =>
    div_le_div_of_nonneg_left zero_le_one (hbpos i) (hb hij)
  have hg0 : ∀ k, 0 ≤ g k := fun k => div_nonneg zero_le_one (hbpos k).le
  have htail := pair_series_error g hg hg0 M
  have hrecip : (∑ k ∈ Finset.range M, (-1 : ℝ) ^ k / b k) =
      ∑ k ∈ Finset.range M, (-1) ^ k * g k := by simp only [g, div_eq_mul_inv, one_mul]
  rw [hrecip] at h
  have hng : (n : ℝ) * g M ≤ 1 := by
    dsimp only [g]
    rw [mul_one_div, div_le_one (hbpos M)]
    exact (by exact_mod_cast hnM : (n : ℝ) ≤ M).trans (hbk M)
  have herror : |(∑ i ∈ Finset.range (n + 1),
      ((⌊((n : ℝ) - ν) / b (2 * i)⌋ : ℝ) -
        (⌊((n : ℝ) - ν) / b (2 * i + 1)⌋ : ℝ))) -
      n * ∑' i : ℕ, (1 / b (2 * i) - 1 / b (2 * i + 1))| ≤ 7 * Real.sqrt n := by
    have ht := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hh := abs_le.mp h
    have htt := abs_le.mp htail
    have hsqrt : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn'
    change |(∑ i ∈ Finset.range (n + 1),
      ((⌊((n : ℝ) - ν) / b (2 * i)⌋ : ℝ) -
        (⌊((n : ℝ) - ν) / b (2 * i + 1)⌋ : ℝ))) -
      n * ∑' i : ℕ, (g (2 * i) - g (2 * i + 1))| ≤ _
    rw [abs_le]
    constructor <;> nlinarith
  simp only [heven, hodd] at herror
  have hc := congrArg (fun z : ℤ => (z : ℝ))
    (residue_count_sum n r m α ν hn hr hrm hα₀ hα₁ hν₀ hν₁ hν)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_sub] at hc
  rw [← hc] at herror
  rw [← tsum_alternating_inv_eq_integral r m hr hrm α hα₀ hα₁]
  simpa only [mul_comm] using herror

open scoped Classical in
private theorem residue_count_total (n m : ℕ) (α ν : ℝ) (hm : 1 ≤ m)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hν : ν ≤ n * α) :
    (∑ r ∈ Finset.Icc 1 m, shiftedFloorResidueCount n α ν r m) = n := by
  let q : ℕ → ℤ := fun d => ⌊((n : ℝ) - ν) / (d : ℝ) + α⌋
  let T : ℕ → Finset ℕ := fun r => (Finset.Icc 1 n).filter (fun d => q d ≡ r [ZMOD m])
  have hge := (shifted_floor_sequence_card_ge n α ν hα₀ hα₁ hν₀ hν₁ hν).1
  have hfilter : (Finset.Icc 1 n).filter (fun d => (1 : ℤ) ≤ q d) = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    simpa only [Nat.card_Icc, Nat.add_sub_cancel, q, hge] using le_rfl (a := n)
  have hq (d : ℕ) (hd : d ∈ Finset.Icc 1 n) : 1 ≤ q d := by
    have hd' : d ∈ (Finset.Icc 1 n).filter (fun d => (1 : ℤ) ≤ q d) := by rwa [hfilter]
    exact (Finset.mem_filter.mp hd').2
  have hex (d : ℕ) (hd : d ∈ Finset.Icc 1 n) : ∃ r ∈ Finset.Icc 1 m, q d ≡ r [ZMOD m] := by
    let t : ℕ := (q d).toNat
    have ht : (t : ℤ) = q d := Int.toNat_of_nonneg (by linarith [hq d hd])
    have hqt := hq d hd
    have ht₁ : 1 ≤ t := by exact_mod_cast (show (1 : ℤ) ≤ t by omega)
    let r : ℕ := (t - 1) % m + 1
    have hr : r ∈ Finset.Icc 1 m := by
      have h := Nat.mod_lt (t - 1) (by omega : 0 < m)
      simp only [Finset.mem_Icc, r]
      omega
    refine ⟨r, hr, ?_⟩
    rw [← ht, Int.natCast_modEq_iff]
    change t % m = ((t - 1) % m + 1) % m
    have he := congrArg (fun a : ℕ => a % m) (Nat.sub_add_cancel ht₁)
    simpa only [Nat.add_mod, Nat.mod_mod] using he.symm
  have he : (Finset.Icc 1 m).biUnion T = Finset.Icc 1 n := by
    ext d
    simp only [Finset.mem_biUnion, T, Finset.mem_filter]
    constructor
    · rintro ⟨r, _, hd, _⟩
      exact hd
    · intro hd
      obtain ⟨r, hr, hmod⟩ := hex d hd
      exact ⟨r, hr, hd, hmod⟩
  have hdis : (↑(Finset.Icc 1 m) : Set ℕ).PairwiseDisjoint T := by
    intro r hr s hs hrs
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    have hmod : (r : ℤ) ≡ s [ZMOD m] :=
      ((Finset.mem_filter.mp hd).2).symm.trans (Finset.mem_filter.mp hd').2
    have hr' := Finset.mem_Icc.mp hr
    have hs' := Finset.mem_Icc.mp hs
    obtain ⟨i, _, hi⟩ := (residue_iff (r : ℤ) m s m (by exact_mod_cast hr'.1)
      (by exact_mod_cast hr'.2) hs'.1 hs'.2).mp hmod
    have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have hrl : (r : ℤ) ≤ m := by exact_mod_cast hr'.2
    have hsl : (1 : ℤ) ≤ s := by exact_mod_cast hs'.1
    have hi0 : (0 : ℤ) ≤ i := by positivity
    have hi' : i = 0 := by nlinarith
    have hrs' : r = s := by
      simp only [hi', Nat.cast_zero, mul_zero, add_zero] at hi
      exact_mod_cast hi
    exact hrs hrs'
  have hc := Finset.card_biUnion hdis
  rw [he] at hc
  simpa only [T, q, shiftedFloorResidueCount, Nat.card_Icc, Nat.add_sub_cancel] using hc.symm

private noncomputable def residueIntegrand (m r : ℕ) (α x : ℝ) : ℝ :=
  (1 - x) * x ^ ((r : ℝ) - 1 - α) / (1 - x ^ m)

private theorem integrand_integrable (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (α : ℝ) (hα : α < 1) :
    IntervalIntegrable (residueIntegrand m r α) MeasureTheory.volume 0 1 := by
  have hp := (ScalarCalculus.hasDerivAt_and_integral_powerLaw (-α)).2 (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hp ⊢
  apply hp.1.mono'
  · apply Measurable.aestronglyMeasurable
    unfold residueIntegrand
    fun_prop
  · apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo
    intro x hx
    have hx₀ : 0 < x := hx.1
    have hx₁ : x < 1 := hx.2
    have hxm : x ^ m ≤ x := pow_le_of_le_one hx.1.le hx.2.le (by omega : m ≠ 0)
    have hd : 0 < 1 - x ^ m := by linarith [hx.2]
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hxpow : x ^ ((r : ℝ) - 1 - α) ≤ x ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)
    rw [Real.norm_of_nonneg (by unfold residueIntegrand; positivity)]
    unfold residueIntegrand
    apply (div_le_iff₀ hd).mpr
    calc
      (1 - x) * x ^ ((r : ℝ) - 1 - α) ≤ (1 - x) * x ^ (-α) :=
        mul_le_mul_of_nonneg_left hxpow (by linarith)
      _ ≤ x ^ (-α) * (1 - x ^ m) := by
        have hpow : 0 ≤ x ^ (-α) := Real.rpow_nonneg hx.1.le _
        nlinarith

private theorem integrand_sum (m : ℕ) (hm : 1 ≤ m) (α x : ℝ) (hx : x ∈ Set.Ioo 0 1) :
    (∑ r ∈ Finset.Icc 1 m, residueIntegrand m r α x) = x ^ (-α) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hxm : x ^ m < 1 := (pow_le_of_le_one hx.1.le hx.2.le (by omega : m ≠ 0)).trans_lt hx.2
  have hd : 1 - x ^ m ≠ 0 := by linarith
  have hg : (∑ i ∈ Finset.range m, x ^ i) * (1 - x) = 1 - x ^ m := by
    have h := geom_sum_mul x m
    nlinarith
  calc
    _ = ((1 - x) * x ^ (-α) / (1 - x ^ m)) * ∑ i ∈ Finset.range m, x ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : ((1 + i : ℕ) : ℝ) - 1 - α = -α + (i : ℝ) := by push_cast; ring
      unfold residueIntegrand
      rw [he, Real.rpow_add_natCast hx.1.ne']
      ring
    _ = x ^ (-α) * ((∑ i ∈ Finset.range m, x ^ i) * (1 - x)) / (1 - x ^ m) := by ring
    _ = x ^ (-α) := by rw [hg]; exact mul_div_cancel_right₀ _ hd

private theorem residue_integral_sum (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (hα : α < 1) :
    (∑ r ∈ Finset.Icc 1 m, ∫ x in (0 : ℝ)..1, residueIntegrand m r α x) =
      1 / (1 - α) := by
  rw [← intervalIntegral.integral_finsetSum]
  · calc
      _ = ∫ x in (0 : ℝ)..1, x ^ (-α) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro x hx
        exact integrand_sum m hm α x hx
      _ = 1 / (1 - α) := by
        simpa only [neg_add_eq_sub] using
          ((ScalarCalculus.hasDerivAt_and_integral_powerLaw (-α)).2 (by linarith)).2
  · intro r hr
    exact integrand_integrable m r hm (Finset.mem_Icc.mp hr).1 α hα

/-- **Integral asymptotics for the shifted floor residue counts.** Let $m \ge 1$ be a natural
number and let $\alpha$ and $\nu$ be real numbers with $0 \le \alpha < 1$ and $0 \le \nu < 1$.
For natural numbers $n$ and $r$ let $\mathcal N_{n,\alpha,\nu,r,m}$ be the number of integers $k$
with $1 \le k \le n$ such that $\lfloor (n - \nu)/k + \alpha \rfloor \equiv r \pmod m$, and put

$$I_r = \int_0^1 \frac{(1 - x)\, x^{r - 1 - \alpha}}{1 - x^m} \, dx.$$

Then there is a constant $C$ such that

$$\Bigl| \mathcal N_{n,\alpha,\nu,1,m} - \Bigl( -\frac{\alpha n}{1 - \alpha} + n I_1 \Bigr) \Bigr|
\le C \sqrt n$$

for every natural number $n \ge 1$ with $\nu \le n\alpha$, and for every natural number $r$ with
$2 \le r \le m$ there is a constant $C_r$ such that
$\bigl| \mathcal N_{n,\alpha,\nu,r,m} - n I_r \bigr| \le C_r \sqrt n$ for every natural number
$n \ge 1$ with $\nu \le n\alpha$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Theorem 37 (`jis-2024-24.2.5-thm-37`). -/
public theorem shiftedFloorResidueCount_asymptotic_integral (m : ℕ)
    (hm : 1 ≤ m) (α ν : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ν ≤ n * α →
      |(shiftedFloorResidueCount n α ν 1 m : ℝ) -
          (-α * n / (1 - α) +
            n * ∫ x in (0 : ℝ)..1, (1 - x) * x ^ (-α) / (1 - x ^ m))|
        ≤ C * Real.sqrt n) ∧
    ∀ r : ℕ, 2 ≤ r → r ≤ m →
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ν ≤ n * α →
        |(shiftedFloorResidueCount n α ν r m : ℝ) -
            n * ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((r : ℝ) - 1 - α) / (1 - x ^ m)|
          ≤ C * Real.sqrt n := by
  constructor
  · refine ⟨7 * m, ?_⟩
    intro n hn hν
    have hset : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : 1 ∉ Finset.Icc 2 m := by simp
    have hc := congrArg (fun k : ℕ => (k : ℝ))
      (residue_count_total n m α ν hm hα₀ hα₁ hν₀ hν₁ hν)
    rw [Nat.cast_sum, hset, Finset.sum_insert hnot] at hc
    have hi := residue_integral_sum m hm α hα₁
    rw [hset, Finset.sum_insert hnot] at hi
    let F : ℕ → ℝ := fun r => (shiftedFloorResidueCount n α ν r m : ℝ) -
      n * ∫ x in (0 : ℝ)..1, residueIntegrand m r α x
    have hsum : (∑ r ∈ Finset.Icc 2 m, F r) =
        (∑ r ∈ Finset.Icc 2 m, (shiftedFloorResidueCount n α ν r m : ℝ)) -
        n * ∑ r ∈ Finset.Icc 2 m, ∫ x in (0 : ℝ)..1, residueIntegrand m r α x := by
      simp only [F, Finset.sum_sub_distrib, Finset.mul_sum]
    have hcoef : -α * n / (1 - α) + n * (1 / (1 - α)) = (n : ℝ) := by
      have hd : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.ne'
      field_simp
      ring
    have hni := congrArg (fun z : ℝ => (n : ℝ) * z) hi
    simp only [residueIntegrand, Nat.cast_one, sub_self, zero_sub] at hi hni
    have he : (shiftedFloorResidueCount n α ν 1 m : ℝ) -
        (-α * n / (1 - α) + n * ∫ x in (0 : ℝ)..1, (1 - x) * x ^ (-α) / (1 - x ^ m)) =
        -(∑ r ∈ Finset.Icc 2 m, F r) := by
      simp only [Nat.cast_one] at hc
      simp only [residueIntegrand] at hsum
      nlinarith [hsum]
    rw [he, abs_neg]
    calc
      _ ≤ ∑ r ∈ Finset.Icc 2 m, |F r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.Icc 2 m, (7 * Real.sqrt n) := by
        apply Finset.sum_le_sum
        intro r hr
        exact residue_integral_error n r m α ν hn (Finset.mem_Icc.mp hr).1
          (Finset.mem_Icc.mp hr).2 hα₀ hα₁ hν₀ hν₁ hν
      _ ≤ (7 * m) * Real.sqrt n := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 2 m).card : ℝ) ≤ m := by
          rw [Nat.card_Icc]
          exact_mod_cast (show m + 1 - 2 ≤ m by omega)
        have hs := Real.sqrt_nonneg (n : ℝ)
        nlinarith
  · intro r hr hrm
    refine ⟨7, ?_⟩
    intro n hn hν
    exact residue_integral_error n r m α ν hn hr hrm hα₀ hα₁ hν₀ hν₁ hν

end

end MetaMathlibExt
