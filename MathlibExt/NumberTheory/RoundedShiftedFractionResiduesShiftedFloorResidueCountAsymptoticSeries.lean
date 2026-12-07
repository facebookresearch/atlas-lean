/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.NumberTheory.ShiftedFloorThresholdCounts
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Series asymptotics for shifted floor residue counts

For `2 ≤ r ≤ m`, `0 ≤ α < 1` and `0 ≤ ν < 1`, the residue count differs from its
reciprocal-series main term by at most a constant times `sqrt n` whenever `n ≥ 1`
and `ν ≤ n * α`. The proof truncates the residue levels, uses the shifted threshold
counts, and bounds the reciprocal tail by a telescoping sum.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 34 (`jis-2024-24.2.5-cor-34`).
-/

namespace MetaMathlibExt

@[expose] public section

private lemma positive_modEq_iff (r m : ℕ) (hm : 0 < m) (hrm : r ≤ m)
    (q : ℤ) (hq : 1 ≤ q) :
    q ≡ r [ZMOD m] ↔ ∃ i : ℕ, q = ((r + i * m : ℕ) : ℤ) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hrm' : (r : ℤ) ≤ m := by exact_mod_cast hrm
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Int.modEq_iff_add_fac.mp h.symm
    have hz0 : 0 ≤ z := by
      by_contra hn
      have hz1 : z ≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left hz1 hm'.le
      nlinarith
    refine ⟨z.toNat, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg hz0]
    nlinarith [hz]
  · rintro ⟨i, rfl⟩
    push_cast
    simp

open scoped Classical in
private lemma initial_residue_count (s : Finset ℕ) (q : ℕ → ℤ) (r m K : ℕ)
    (hm : 0 < m) (hrm : r ≤ m) (hq : ∀ k ∈ s, 1 ≤ q k) :
    (s.filter (fun k => q k ≡ r [ZMOD m] ∧ q k < ((r + K * m : ℕ) : ℤ))).card =
      ∑ i ∈ Finset.range K, (s.filter (fun k => q k = ((r + i * m : ℕ) : ℤ))).card := by
  let t := (Finset.range K).image (fun i : ℕ => ((r + i * m : ℕ) : ℤ))
  have hfilter : s.filter (fun k => q k ≡ r [ZMOD m] ∧ q k < ((r + K * m : ℕ) : ℤ)) =
      s.filter (fun k => q k ∈ t) := by
    apply Finset.filter_congr
    intro k hk
    simp only [t, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hmod, hlt⟩
      obtain ⟨i, hi⟩ := (positive_modEq_iff r m hm hrm (q k) (hq k hk)).mp hmod
      refine ⟨i, ?_, hi.symm⟩
      rw [hi] at hlt
      apply Nat.lt_of_mul_lt_mul_right
      exact Nat.lt_of_add_lt_add_left (by exact_mod_cast hlt : r + i * m < r + K * m)
    · rintro ⟨i, hi, heq⟩
      refine ⟨(positive_modEq_iff r m hm hrm (q k) (hq k hk)).mpr ⟨i, heq.symm⟩, ?_⟩
      rw [← heq]
      exact_mod_cast Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hi hm) r
  rw [hfilter, ← Finset.sum_card_fiberwise_eq_card_filter s t q]
  dsimp [t]
  rw [Finset.sum_image]
  intro i _ j _ hij
  dsimp only at hij
  have heq : r + i * m = r + j * m := by exact_mod_cast hij
  exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel heq)

open scoped Classical in
private lemma exact_level_card (s : Finset ℕ) (q : ℕ → ℤ) (k : ℤ) :
    ((s.filter (fun d => q d = k)).card : ℤ) =
      (s.filter (fun d => k ≤ q d)).card - (s.filter (fun d => k + 1 ≤ q d)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := s.filter (fun d => k ≤ q d))
    (fun d => k + 1 ≤ q d)
  have hhi : (s.filter (fun d => k ≤ q d)).filter (fun d => k + 1 ≤ q d) =
      s.filter (fun d => k + 1 ≤ q d) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro d _
    omega
  have hlo : (s.filter (fun d => k ≤ q d)).filter (fun d => ¬ k + 1 ≤ q d) =
      s.filter (fun d => q d = k) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro d _
    omega
  rw [hhi, hlo] at h
  have h' : ((s.filter (fun d => k + 1 ≤ q d)).card : ℤ) +
      (s.filter (fun d => q d = k)).card = (s.filter (fun d => k ≤ q d)).card := by
    exact_mod_cast h
  omega

private lemma paired_series_tail (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, g i ≤ f i) (hnext : ∀ i, f (i + 1) ≤ g i) :
    Summable (fun i => f i - g i) ∧ ∀ K : ℕ,
      0 ≤ (∑' i, (f i - g i)) - ∑ i ∈ Finset.range K, (f i - g i) ∧
      (∑' i, (f i - g i)) - ∑ i ∈ Finset.range K, (f i - g i) ≤ f K := by
  have hnonneg (i : ℕ) : 0 ≤ f i - g i := sub_nonneg.mpr (hfg i)
  have hbound (K L : ℕ) : ∑ i ∈ Finset.range L, (f (i + K) - g (i + K)) ≤ f K := by
    calc
      _ ≤ ∑ i ∈ Finset.range L, (f (i + K) - f (i + K + 1)) :=
        Finset.sum_le_sum fun i _ => sub_le_sub_left (hnext (i + K)) _
      _ = f K - f (L + K) := by
        simpa only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1] using
          Finset.sum_range_sub' (fun i => f (i + K)) L
      _ ≤ f K := sub_le_self _ (hf _)
  have hs := summable_of_sum_range_le hnonneg (by simpa using hbound 0)
  refine ⟨hs, fun K => ?_⟩
  have heq := hs.sum_add_tsum_nat_add K
  have htail0 : 0 ≤ ∑' i, (f (i + K) - g (i + K)) := tsum_nonneg fun i => hnonneg _
  have htail1 := Real.tsum_le_of_sum_range_le (fun i => hnonneg (i + K)) (hbound K)
  constructor <;> linarith

private lemma floor_pair_error (n : ℕ) (ν a b : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |((⌊((n : ℝ) - ν) / a⌋ : ℝ) - (⌊((n : ℝ) - ν) / b⌋ : ℝ)) -
      n * (1 / a - 1 / b)| ≤ 2 := by
  have herr (d : ℝ) (hd : 1 ≤ d) :
      -2 ≤ (⌊((n : ℝ) - ν) / d⌋ : ℝ) - n / d ∧
      (⌊((n : ℝ) - ν) / d⌋ : ℝ) - n / d ≤ 0 := by
    have hd0 : 0 < d := zero_lt_one.trans_le hd
    have hfl := Int.floor_le (((n : ℝ) - ν) / d)
    have hlt := Int.lt_floor_add_one (((n : ℝ) - ν) / d)
    have hdiff : (n : ℝ) / d - ((n : ℝ) - ν) / d ≤ 1 := by
      rw [← sub_div, div_le_one hd0]
      linarith
    have hle := div_le_div_of_nonneg_right (sub_le_self (n : ℝ) hν₀) hd0.le
    constructor <;> linarith
  obtain ⟨ha0, ha1⟩ := herr a ha
  obtain ⟨hb0, hb1⟩ := herr b hb
  rw [mul_sub, mul_one_div, mul_one_div, abs_le]
  constructor <;> linarith

/-- **Series asymptotics for the shifted floor residue counts with $2 \le r \le m$.** Let $r$ and
$m$ be natural numbers with $2 \le r \le m$, and let $\alpha$ and $\nu$ be real numbers with
$0 \le \alpha < 1$ and $0 \le \nu < 1$. For a natural number $n$ let
$\mathcal N_{n,\alpha,\nu,r,m}$ be the number of integers $k$ with $1 \le k \le n$ such that
$\lfloor (n - \nu)/k + \alpha \rfloor \equiv r \pmod m$, and put

$$S = \sum_{i \ge 0} \Bigl( \frac{1}{r + im - \alpha} - \frac{1}{r + 1 + im - \alpha} \Bigr).$$

Then there is a constant $C$ such that
$\bigl| \mathcal N_{n,\alpha,\nu,r,m} - nS \bigr| \le C \sqrt n$ for every natural number
$n \ge 1$ with $\nu \le n\alpha$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 34 (`jis-2024-24.2.5-cor-34`). -/
public theorem shiftedFloorResidueCount_asymptotic_series (r m : ℕ)
    (hr : 2 ≤ r) (hrm : r ≤ m) (α ν : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ν ≤ n * α →
      |(shiftedFloorResidueCount n α ν r m : ℝ) -
          n * ∑' i : ℕ, (1 / ((r : ℝ) + i * m - α) - 1 / ((r : ℝ) + 1 + i * m - α))|
        ≤ C * Real.sqrt n := by
  classical
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm : 0 < m := by omega
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hr.trans hrm
  let b (i : ℕ) : ℝ := (r : ℝ) + i * m - α
  let a (i : ℕ) : ℝ := 1 / b i - 1 / (b i + 1)
  have hb (i : ℕ) : 1 ≤ b i := by
    dsimp [b]
    have hi : 0 ≤ (i : ℝ) * m := mul_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg m)
    linarith
  have hbpos (i : ℕ) : 0 < b i := zero_lt_one.trans_le (hb i)
  have hbindex (i : ℕ) : (i : ℝ) ≤ b i := by
    have hi := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ m by linarith) (Nat.cast_nonneg i)
    dsimp [b]
    linarith
  have hbnext (i : ℕ) : b i + 1 ≤ b (i + 1) := by
    dsimp [b]
    push_cast
    nlinarith
  have hseries := (paired_series_tail (fun i => 1 / b i) (fun i => 1 / (b i + 1))
    (fun i => (one_div_pos.mpr (hbpos i)).le)
    (fun i => one_div_le_one_div_of_le (hbpos i) (by linarith))
    (fun i => one_div_le_one_div_of_le (by linarith [hbpos i]) (hbnext i))).2
  have ha (i : ℕ) : a i =
      1 / ((r : ℝ) + i * m - α) - 1 / ((r : ℝ) + 1 + i * m - α) := by
    dsimp [a, b]
    congr 2
    ring
  refine ⟨6, fun n hn hnαν => ?_⟩
  simp_rw [← ha]
  let x : ℝ := (n : ℝ) - ν
  let s := Finset.Icc 1 n
  let q (d : ℕ) : ℤ := ⌊x / d + α⌋
  let K : ℕ := ⌊Real.sqrt n⌋₊ + 1
  let F (i : ℕ) : ℝ := (⌊x / b i⌋ : ℝ) - (⌊x / (b i + 1)⌋ : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxn : x ≤ n := sub_le_self _ hν₀
  have ht := shifted_floor_sequence_card_ge n α ν hα₀ hα₁ hν₀ hν₁ hnαν
  have hq : ∀ d ∈ s, 1 ≤ q d := by
    refine (Finset.card_filter_eq_iff (s := s) (p := fun d => 1 ≤ q d)).mp ?_
    simpa [s, q, x] using ht.1
  have hge (k : ℕ) (hk : 2 ≤ k) :
      ((s.filter (fun d => (k : ℤ) ≤ q d)).card : ℝ) =
        (⌊x / ((k : ℝ) - α)⌋ : ℝ) := by
    exact_mod_cast ht.2 k hk
  have hlevel (i : ℕ) :
      ((s.filter (fun d => q d = ((r + i * m : ℕ) : ℤ))).card : ℝ) = F i := by
    have h := exact_level_card s q ((r + i * m : ℕ) : ℤ)
    have h' : ((s.filter (fun d => q d = ((r + i * m : ℕ) : ℤ))).card : ℝ) =
        (s.filter (fun d => ((r + i * m : ℕ) : ℤ) ≤ q d)).card -
          (s.filter (fun d => ((r + i * m : ℕ) : ℤ) + 1 ≤ q d)).card := by
      exact_mod_cast h
    have hcast : ((r + i * m : ℕ) : ℤ) + 1 = ((r + i * m + 1 : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hcast, hge (r + i * m) (by omega), hge (r + i * m + 1) (by omega)] at h'
    have hden : ((r + i * m + 1 : ℕ) : ℝ) - α = b i + 1 := by
      dsimp [b]
      push_cast
      ring
    have hden0 : ((r + i * m : ℕ) : ℝ) - α = b i := by
      dsimp [b]
      push_cast
      rfl
    rw [hden0, hden] at h'
    exact h'
  let A := s.filter (fun d => q d ≡ r [ZMOD m])
  have hlow : ((A.filter (fun d => q d < ((r + K * m : ℕ) : ℤ))).card : ℝ) =
      ∑ i ∈ Finset.range K, F i := by
    have h := initial_residue_count s q r m K hm hrm hq
    have h' := congrArg (fun z : ℕ => (z : ℝ)) h
    simpa only [A, Finset.filter_filter, Nat.cast_sum, hlevel] using h'
  have hsplit := Finset.card_filter_add_card_filter_not (s := A)
    (fun d => q d < ((r + K * m : ℕ) : ℤ))
  have hhigh : (A.filter (fun d => ¬ q d < ((r + K * m : ℕ) : ℤ))).card ≤
      (s.filter (fun d => ((r + K * m : ℕ) : ℤ) ≤ q d)).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hdA, hdq⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hdA).1, le_of_not_gt hdq⟩
  have hcount : |(shiftedFloorResidueCount n α ν r m : ℝ) -
      ∑ i ∈ Finset.range K, F i| ≤ (n : ℝ) / b K := by
    have hsplit' : ((A.filter (fun d => q d < ((r + K * m : ℕ) : ℤ))).card : ℝ) +
        (A.filter (fun d => ¬ q d < ((r + K * m : ℕ) : ℤ))).card = A.card := by
      exact_mod_cast hsplit
    have hhigh' : ((A.filter (fun d => ¬ q d < ((r + K * m : ℕ) : ℤ))).card : ℝ) ≤
        (⌊x / b K⌋ : ℝ) := by
      have hh := hge (r + K * m) (by omega)
      have hc : ((r + K * m : ℕ) : ℝ) - α = b K := by dsimp [b]; push_cast; rfl
      rw [hc] at hh
      rw [← hh]
      exact_mod_cast hhigh
    have hA : (shiftedFloorResidueCount n α ν r m : ℝ) = A.card := rfl
    rw [hA, ← hlow, ← hsplit', add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact hhigh'.trans ((Int.floor_le _).trans
      (div_le_div_of_nonneg_right hxn (hbpos K).le))
  have hfinite : |(∑ i ∈ Finset.range K, F i) -
      n * ∑ i ∈ Finset.range K, a i| ≤ 2 * K := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range K, |F i - n * a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range K, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact floor_pair_error n ν (b i) (b i + 1) hν₀ hν₁ (hb i) (by linarith [hb i])
      _ = 2 * K := by simp [mul_comm]
  have htail : |(n : ℝ) * (∑ i ∈ Finset.range K, a i) - n * ∑' i, a i| ≤ n / b K := by
    obtain ⟨htail0, htail1⟩ := hseries K
    change 0 ≤ (∑' i, a i) - ∑ i ∈ Finset.range K, a i at htail0
    change (∑' i, a i) - ∑ i ∈ Finset.range K, a i ≤ 1 / b K at htail1
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm,
      abs_of_nonneg htail0]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htail1 (Nat.cast_nonneg n)
  have hsqrt1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn'
  have hKsqrt : Real.sqrt n < K := by
    dsimp [K]
    push_cast
    exact Nat.lt_floor_add_one _
  have hKle : (K : ℝ) ≤ Real.sqrt n + 1 := by
    dsimp [K]
    push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]
  have hdiv : (n : ℝ) / b K ≤ Real.sqrt n := by
    calc
      _ ≤ (n : ℝ) / K := div_le_div_of_nonneg_left (Nat.cast_nonneg n)
        ((zero_lt_one.trans_le hsqrt1).trans hKsqrt) (hbindex K)
      _ ≤ (n : ℝ) / Real.sqrt n := div_le_div_of_nonneg_left (Nat.cast_nonneg n)
        (zero_lt_one.trans_le hsqrt1) hKsqrt.le
      _ = Real.sqrt n := Real.div_sqrt
  calc
    _ ≤ |(shiftedFloorResidueCount n α ν r m : ℝ) - ∑ i ∈ Finset.range K, F i| +
        |(∑ i ∈ Finset.range K, F i) - n * ∑ i ∈ Finset.range K, a i| +
        |(n : ℝ) * (∑ i ∈ Finset.range K, a i) - n * ∑' i, a i| := by
      have heq : (shiftedFloorResidueCount n α ν r m : ℝ) - n * ∑' i, a i =
          ((shiftedFloorResidueCount n α ν r m : ℝ) - ∑ i ∈ Finset.range K, F i) +
          ((∑ i ∈ Finset.range K, F i) - n * ∑ i ∈ Finset.range K, a i) +
          ((n : ℝ) * (∑ i ∈ Finset.range K, a i) - n * ∑' i, a i) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ n / b K + 2 * K + n / b K := add_le_add (add_le_add hcount hfinite) htail
    _ ≤ 6 * Real.sqrt n := by linarith

end

end MetaMathlibExt
