/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Analysis.Convex.GreedyMajorization
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Shannon entropy bounds given the largest entry

Let `n ≥ 1` and let `p : Fin n → ℝ` have nonnegative entries in decreasing order
(`Antitone p`) with `∑ i, p i = 1`. Write `M = p 0` for its largest entry, `h = Real.negMulLog`
(`h x = -x * log x`, natural logarithm, `h 0 = 0`) and `H(p) = ∑ i, h (p i)` for its Shannon
entropy. Then `1/n ≤ M ≤ 1` and `H_min(M) ≤ H(p) ≤ H_max(M, n)`, where

* `H_max(M, n) = h M + (n - 1) * h ((1 - M) / (n - 1))`, whose second term is `0` for `n = 1`;
* `H_min(M) = (⌈1/M⌉ - 1) * h M + h (1 - (⌈1/M⌉ - 1) * M)`, which does not involve `n`.

For every `M ∈ [1/n, 1]` both bounds are attained by such vectors of length `n` with
`p 0 = M`: `H_max` at `(M, (1 - M) / (n - 1), …, (1 - M) / (n - 1))`, and `H_min` at
`(M, …, M, 1 - (⌈1/M⌉ - 1) * M, 0, …, 0)`, with `⌈1/M⌉ - 1` entries `M`, which for `M ≥ 1/2` is
`(M, 1 - M, 0, …, 0)` (just `(M)` when `n = 1`). The map `M ↦ H_max(M, n)` is strictly
decreasing on `[1/n, 1]`, the map `M ↦ H_min(M)` is strictly decreasing on `(0, 1]`, and for
each natural number `K`, `H_min(M) = (K - 1) * h M + h (1 - (K - 1) * M)` when
`(K - 1) * M < 1 ≤ K * M`.

The lower bound is the greedy majorization bound `ConvexOn.sum_le_mul_add_of_sum_eq` for the
convex function `x ↦ x * log x`, which needs only the entries to lie in `[0, M]`. Its strict
monotonicity comes from the equality case `StrictConvexOn.sum_eq_mul_add_iff_of_sum_eq`: for
`a < b`, the vector attaining `H_min(a)` has all entries below `b`, so its entropy exceeds
`H_min(b)`. The upper bound is Jensen's inequality `ConcaveOn.le_map_sum` for the `n - 1`
entries after the largest; for `n ≥ 2`, `H_max(M, n)` is Mathlib's `Real.qaryEntropy n (1 - M)`,
whose monotonicity is `Real.qaryEntropy_strictMonoOn`.

## Main result

* `entropy_bounds_of_largest_entry`

## References

* M. L. Morrison, N. A. Rosenberg, *Mathematical bounds on Shannon entropy given the abundance
  of the ith most abundant taxon*, J. Math. Biol. 87 (2023), article 76, Equation (1) and
  Propositions 1 and 2, <https://doi.org/10.1007/s00285-023-01997-3>.
* A. J. Aw, N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
  majorization*, J. Math. Biol. 77 (2018), 711–737, Corollary 3.16.
-/

public section

open Finset Real

namespace MathlibExt.InformationTheory.RankedEntropyBounds

/-- For `0 < M`, the integer `K = ⌈1/M⌉` satisfies `1 ≤ K` and `(K - 1) * M < 1 ≤ K * M`. -/
private theorem ceil_facts {M : ℝ} (hM : 0 < M) :
    1 ≤ ⌈1 / M⌉ ∧ ((⌈1 / M⌉ : ℝ) - 1) * M < 1 ∧ 1 ≤ (⌈1 / M⌉ : ℝ) * M := by
  have h1 : 0 < 1 / M := by positivity
  refine ⟨Int.one_le_ceil_iff.2 h1, ?_, ?_⟩
  · have h := Int.ceil_lt_add_one (1 / M)
    have h' : ((⌈1 / M⌉ : ℝ) - 1) * M < 1 / M * M :=
      mul_lt_mul_of_pos_right (by linarith) hM
    rwa [div_mul_cancel₀ 1 hM.ne'] at h'
  · have h' : 1 / M * M ≤ (⌈1 / M⌉ : ℝ) * M :=
      mul_le_mul_of_nonneg_right (Int.le_ceil (1 / M)) hM.le
    rwa [div_mul_cancel₀ 1 hM.ne'] at h'

/-- For `0 < M ≤ 1`, `q = ⌊1/M⌋₊` satisfies `1 ≤ q` and `0 ≤ 1 - q * M < M`. -/
private theorem floor_facts {M : ℝ} (hM : 0 < M) (hM1 : M ≤ 1) :
    1 ≤ ⌊1 / M⌋₊ ∧ 0 ≤ 1 - (⌊1 / M⌋₊ : ℝ) * M ∧ 1 - (⌊1 / M⌋₊ : ℝ) * M < M := by
  have h0 : 0 ≤ 1 / M := by positivity
  have hfl : (⌊1 / M⌋₊ : ℝ) ≤ 1 / M := Nat.floor_le h0
  have hlt : 1 / M < ⌊1 / M⌋₊ + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.one_le_floor_iff, le_div_iff₀ hM]; linarith
  · have h := mul_le_mul_of_nonneg_right hfl hM.le
    rw [div_mul_cancel₀ 1 hM.ne'] at h; linarith
  · have h := mul_lt_mul_of_pos_right hlt hM
    rw [div_mul_cancel₀ 1 hM.ne'] at h; linarith

/-- The lower bound in the form with `⌈1/M⌉ - 1` entries `M` equals the form with `⌊1/M⌋`
entries `M`: if `1/M` is an integer both have `1/M` entries `M`, and otherwise
`⌈1/M⌉ = ⌊1/M⌋ + 1`. -/
private theorem ceil_form_eq_floor_form {M : ℝ} (hM : 0 < M) :
    ((⌈1 / M⌉ : ℝ) - 1) * negMulLog M + negMulLog (1 - ((⌈1 / M⌉ : ℝ) - 1) * M) =
      (⌊1 / M⌋₊ : ℝ) * negMulLog M + negMulLog (1 - (⌊1 / M⌋₊ : ℝ) * M) := by
  have h0 : 0 ≤ 1 / M := by positivity
  have hfl : (⌊1 / M⌋₊ : ℝ) ≤ 1 / M := Nat.floor_le h0
  have hlt : 1 / M < ⌊1 / M⌋₊ + 1 := Nat.lt_floor_add_one _
  set q := ⌊1 / M⌋₊ with hq
  rcases eq_or_lt_of_le hfl with heq | hlt'
  · have hceil : ⌈1 / M⌉ = (q : ℤ) := by rw [← heq, Int.ceil_natCast]
    have hqM : (q : ℝ) * M = 1 := by rw [heq, div_mul_cancel₀ 1 hM.ne']
    have e1 : 1 - ((q : ℝ) - 1) * M = M := by linear_combination -hqM
    rw [hceil, Int.cast_natCast, e1, hqM, sub_self, negMulLog_zero]
    ring
  · have hceil : ⌈1 / M⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    simp only [hceil, Int.cast_add, Int.cast_natCast, Int.cast_one, add_sub_cancel_right]

/-- The greedy lower bound: if `0 < M`, every `x i` with `i ∈ s` lies in `[0, M]` and
`∑ i ∈ s, x i = 1`, then `(⌈1/M⌉ - 1) * h M + h (1 - (⌈1/M⌉ - 1) * M) ≤ ∑ i ∈ s, h (x i)`. -/
private theorem le_sum_negMulLog {ι : Type*} {s : Finset ι} {x : ι → ℝ} {M : ℝ} (hM : 0 < M)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 M) (hsum : ∑ i ∈ s, x i = 1) :
    ((⌈1 / M⌉ : ℝ) - 1) * negMulLog M + negMulLog (1 - ((⌈1 / M⌉ : ℝ) - 1) * M) ≤
      ∑ i ∈ s, negMulLog (x i) := by
  obtain ⟨-, hlt, hle⟩ := ceil_facts hM
  have h0 : (0 : ℝ) ≤ 1 / M := by positivity
  have hK1 : 1 ≤ ⌈1 / M⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hcast : ((⌈1 / M⌉₊ - 1 : ℕ) : ℝ) = (⌈1 / M⌉ : ℝ) - 1 := by
    rw [Nat.cast_sub hK1, natCast_ceil_eq_intCast_ceil h0, Nat.cast_one]
  have hconv : ConvexOn ℝ (Set.Icc 0 M) fun y : ℝ => y * log y :=
    convexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 M)
  have key := hconv.sum_le_mul_add_of_sum_eq (q := ⌈1 / M⌉₊ - 1)
    (r := 1 - ((⌈1 / M⌉ : ℝ) - 1) * M) (by simp) hx ⟨by linarith, by linarith⟩
    (by rw [hsum, hcast]; ring)
  rw [hcast] at key
  simp only [negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- The strict greedy lower bound: if moreover `M ≤ 1` and every `x i` with `i ∈ s` is below
`M`, the bound of `le_sum_negMulLog` is strict. -/
private theorem lt_sum_negMulLog {ι : Type*} {s : Finset ι} {x : ι → ℝ} {M : ℝ} (hM : 0 < M)
    (hM1 : M ≤ 1) (hx : ∀ i ∈ s, x i ∈ Set.Ico 0 M) (hsum : ∑ i ∈ s, x i = 1) :
    ((⌈1 / M⌉ : ℝ) - 1) * negMulLog M + negMulLog (1 - ((⌈1 / M⌉ : ℝ) - 1) * M) <
      ∑ i ∈ s, negMulLog (x i) := by
  classical
  rw [ceil_form_eq_floor_form hM]
  obtain ⟨hq1, hr0, hrM⟩ := floor_facts hM hM1
  have hx' : ∀ i ∈ s, x i ∈ Set.Icc 0 M := fun i hi => ⟨(hx i hi).1, (hx i hi).2.le⟩
  have hsum' : ∑ i ∈ s, x i = ⌊1 / M⌋₊ * M + (1 - ⌊1 / M⌋₊ * M) := by rw [hsum]; ring
  have hstrict : StrictConvexOn ℝ (Set.Icc 0 M) fun y : ℝ => y * log y :=
    strictConvexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 M)
  have hle := hstrict.convexOn.sum_le_mul_add_of_sum_eq (by simp) hx' ⟨hr0, hrM.le⟩ hsum'
  have hne : ∑ i ∈ s, (fun y : ℝ => y * log y) (x i) ≠
      ⌊1 / M⌋₊ * (fun y : ℝ => y * log y) M + (fun y : ℝ => y * log y) (1 - ⌊1 / M⌋₊ * M) := by
    intro heq
    have hcard := ((hstrict.sum_eq_mul_add_iff_of_sum_eq (by simp) hx' ⟨hr0, hrM⟩ hsum').1 heq).2
    have hempty : (s.filter fun i => x i = M) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i hi h => (hx i hi).2.ne h
    rw [hempty, Finset.card_empty] at hcard
    omega
  have hlt := lt_of_le_of_ne hle hne
  simp only [negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- The sum of `φ ∘ G` over `range n`, for the greedy sequence `G = (M, …, M, r, 0, …)` with
`K - 1` entries `M`, `1 ≤ K ≤ n` and `φ 0 = 0`, is `(K - 1) * φ M + φ r`. -/
private theorem sum_greedy (φ : ℝ → ℝ) (hφ : φ 0 = 0) {K n : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n)
    {M r : ℝ} {G : ℕ → ℝ}
    (hG : ∀ k, G k = if k + 1 < K then M else if k + 1 = K then r else 0) :
    ∑ k ∈ range n, φ (G k) = ((K : ℝ) - 1) * φ M + φ r := by
  rw [← Finset.sum_range_add_sum_Ico _ hKn]
  have h2 : ∑ k ∈ Ico K n, φ (G k) = 0 := Finset.sum_eq_zero fun k hk => by
    rw [Finset.mem_Ico] at hk
    rw [hG, ite_eq_right (by omega), ite_eq_right (by omega), hφ]
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  rw [h2, add_zero, Finset.sum_range_succ, hG j, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
    Finset.sum_congr rfl fun k hk => by
      rw [hG k, ite_eq_left (by rw [Finset.mem_range] at hk; omega)]]
  simp

/-- The greedy sequence `G = (M, …, M, 1 - (⌈1/M⌉ - 1) * M, 0, …)`, with `⌈1/M⌉ - 1` entries `M`,
for `0 < M ≤ 1`: its terms lie in `[0, M]`, it is antitone with `G 0 = M`, and over `range n`
with `⌈1/M⌉ ≤ n` it sums to `1`, with entropy `(⌈1/M⌉ - 1) * h M + h (1 - (⌈1/M⌉ - 1) * M)`.
For `1/2 ≤ M` it is `(M, 1 - M, 0, …)`. -/
private theorem greedy_facts {M : ℝ} (hM : 0 < M) (hM1 : M ≤ 1) {G : ℕ → ℝ}
    (hG : ∀ k : ℕ, G k = if (k : ℤ) + 1 < ⌈1 / M⌉ then M
      else if (k : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0) :
    (∀ k, G k ∈ Set.Icc 0 M) ∧ Antitone G ∧ G 0 = M ∧
      (∀ n, ⌈1 / M⌉₊ ≤ n → ∑ k ∈ range n, G k = 1 ∧
        ∑ k ∈ range n, negMulLog (G k) =
          ((⌈1 / M⌉ : ℝ) - 1) * negMulLog M + negMulLog (1 - ((⌈1 / M⌉ : ℝ) - 1) * M)) ∧
      (1 / 2 ≤ M → ∀ k, G k = if k = 0 then M else if k = 1 then 1 - M else 0) := by
  obtain ⟨hz1, hlt, hle⟩ := ceil_facts hM
  have h0 : (0 : ℝ) ≤ 1 / M := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈1 / M⌉₊ := ⟨_, rfl⟩
  have hKz : (K : ℤ) = ⌈1 / M⌉ := by rw [hK]; exact Int.natCast_ceil_eq_ceil h0
  have hKr : (K : ℝ) = (⌈1 / M⌉ : ℝ) := by rw [hK]; exact natCast_ceil_eq_intCast_ceil h0
  have hK1 : 1 ≤ K := by omega
  rw [← hKr] at hlt hle
  have hG' : ∀ k, G k = if k + 1 < K then M else if k + 1 = K then 1 - ((K : ℝ) - 1) * M
      else 0 := by
    intro k
    rw [hG k, ← hKr, ← hKz]
    by_cases h1 : k + 1 < K
    · rw [ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right (by omega), ite_eq_right h1]
      by_cases h2 : k + 1 = K
      · rw [ite_eq_left (by omega), ite_eq_left h2]
      · rw [ite_eq_right (by omega), ite_eq_right h2]
  have hr0 : 0 ≤ 1 - ((K : ℝ) - 1) * M := by linarith
  have hrM : 1 - ((K : ℝ) - 1) * M ≤ M := by linarith
  have hmem : ∀ k, G k ∈ Set.Icc 0 M := fun k => by
    rw [hG' k]
    split_ifs
    · exact ⟨hM.le, le_rfl⟩
    · exact ⟨hr0, hrM⟩
    · exact ⟨le_rfl, hM.le⟩
  refine ⟨hmem, antitone_nat_of_succ_le fun k => ?_, ?_, fun n hn => ?_, fun hM2 k => ?_⟩
  · rw [hG' (k + 1), hG' k]
    split_ifs <;> first | omega | linarith
  · rw [hG' 0]
    split_ifs with h1 h2
    · rfl
    · -- `K = 1`, so `M = 1`
      have hK' : (K : ℝ) = 1 := by exact_mod_cast h2.symm
      rw [hK'] at hle ⊢
      linarith
    · omega
  · rw [← hK] at hn
    refine ⟨?_, ?_⟩
    · have h := sum_greedy id rfl hK1 hn hG'
      simp only [id] at h
      rw [h]
      ring
    · rw [sum_greedy negMulLog negMulLog_zero hK1 hn hG', hKr]
  · -- `1 ≤ K ≤ 2`, as `(K - 1) / 2 ≤ (K - 1) * M < 1`
    have hK2 : K ≤ 2 := by
      have h3 : ((K : ℝ) - 1) * (1 / 2) ≤ ((K : ℝ) - 1) * M :=
        mul_le_mul_of_nonneg_left hM2 (sub_nonneg.2 (by exact_mod_cast hK1))
      have h4 : (K : ℝ) < 3 := by linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    rw [hG' k]
    rcases (show K = 1 ∨ K = 2 by omega) with rfl | rfl
    · have hM' : M = 1 := by push_cast at hle; linarith
      subst hM'
      split_ifs <;> first | omega | (push_cast; ring)
    · split_ifs <;> first | omega | (push_cast; ring)

/-- The vector `(M, c, …, c)` of length `m + 1`, with `c = (1 - M) / m` and `1/(m + 1) ≤ M ≤ 1`:
its terms are nonnegative, it is antitone with first term `M`, and it sums to `1` with entropy
`h M + m * h c`. -/
private theorem even_facts {m : ℕ} {M : ℝ} (hIM : 1 / ((m + 1 : ℕ) : ℝ) ≤ M) (hM1 : M ≤ 1)
    {u : Fin (m + 1) → ℝ} (hu : ∀ i, u i = if (i : ℕ) = 0 then M else (1 - M) / m) :
    (∀ i, 0 ≤ u i) ∧ Antitone u ∧ ∑ i, u i = 1 ∧ u 0 = M ∧
      ∑ i, negMulLog (u i) = negMulLog M + m * negMulLog ((1 - M) / m) := by
  have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hIM' : 1 ≤ ((m : ℝ) + 1) * M := by
    rw [div_le_iff₀ hm1] at hIM; push_cast at hIM; linarith
  have hM0 : 0 < M := by
    by_contra h
    have : ((m : ℝ) + 1) * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  have hc0 : 0 ≤ (1 - M) / m := div_nonneg (by linarith) (Nat.cast_nonneg m)
  have hcM : (1 - M) / m ≤ M := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [Nat.cast_zero, div_zero]
      exact hM0.le
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_le_iff₀ hm']; linarith
  have htail : ∀ g : ℝ → ℝ, ∑ i : Fin m, g (u i.succ) = m * g ((1 - M) / m) := fun g => by
    rw [Finset.sum_congr rfl fun i _ => by rw [hu, ite_eq_right (by simp)]]
    simp
  have hu0 : u 0 = M := by rw [hu, ite_eq_left (by simp)]
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_, hu0, ?_⟩
  · rw [hu]; split_ifs
    · exact hM0.le
    · exact hc0
  · rw [hu, hu]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hcM | omega
  · rw [Fin.sum_univ_succ, hu0]
    have h := htail id
    simp only [id] at h
    rw [h]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have : M = 1 := by norm_num at hIM; linarith
      simp [this]
    · have hm' : (m : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  · rw [Fin.sum_univ_succ, hu0, htail negMulLog]

/-- Jensen's bound: a nonnegative vector of length `m + 1` summing to `1` has entropy at
most `h (p 0) + m * h ((1 - p 0) / m)`. -/
private theorem sum_negMulLog_le {m : ℕ} {p : Fin (m + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    ∑ i, negMulLog (p i) ≤ negMulLog (p 0) + m * negMulLog ((1 - p 0) / m) := by
  rw [Fin.sum_univ_succ] at hsum ⊢
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hJ := concaveOn_negMulLog.le_map_sum (t := univ) (w := fun _ : Fin m => 1 / (m : ℝ))
    (p := fun i => p i.succ) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun i _ => hp i.succ)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have hs : ∑ i : Fin m, p i.succ = 1 - p 0 := by linarith
  rw [hs] at hJ
  have h1 : (1 - p 0) / m = 1 / m * (1 - p 0) := by ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left hJ hm'.le
  rw [← mul_assoc, mul_one_div_cancel hm'.ne', one_mul] at h2
  linarith

/-- For `n ≥ 2`, the upper bound is the `n`-ary entropy of `1 - M`:
`h M + (n - 1) * h ((1 - M) / (n - 1)) = qaryEntropy n (1 - M)`. -/
private theorem upper_eq_qaryEntropy {n : ℕ} (hn : 2 ≤ n) (M : ℝ) :
    negMulLog M + (n - 1) * negMulLog ((1 - M) / (n - 1)) = qaryEntropy n (1 - M) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [HammingBallVolume.qaryEntropy_eq, div_eq_mul_inv, negMulLog_mul, sub_sub_cancel]
  simp only [negMulLog, log_inv]
  field_simp
  ring

/-- **Shannon entropy bounds given the largest abundance.** Let $n \ge 1$. A ranked frequency
vector of length $n$ is a vector $p = (p_0, \dots, p_{n-1})$ of reals, indexed from $0$, with
$p_0 \ge p_1 \ge \dots \ge p_{n-1} \ge 0$ and $\sum_i p_i = 1$; its largest frequency is $p_0$.
Its Shannon entropy is $H(p) = \sum_i h(p_i)$, where $h(x) = -x \log x$, $h(0) = 0$ and
$\log$ is the natural logarithm. For real $M$ put

$$H_{\max}(M, n) = h(M) + (n - 1)\, h\!\left(\frac{1 - M}{n - 1}\right), \qquad
H_{\min}(M) = \bigl(\lceil 1/M \rceil - 1\bigr)\, h(M) +
h\bigl(1 - (\lceil 1/M \rceil - 1) M\bigr),$$

where for $n = 1$ the term $(n - 1)\, h\bigl((1 - M)/(n - 1)\bigr)$ is $0$, as its factor
$n - 1$ is $0$ (Lean also reads $(1 - M)/0$ as $0$).

1. Every ranked frequency vector $p$ of length $n$ satisfies $1/n \le p_0 \le 1$ and
   $H_{\min}(p_0) \le H(p) \le H_{\max}(p_0, n)$.
2. For $1/n \le M \le 1$, the vector $p^{*}$ of length $n$ with $p^{*}_0 = M$ and
   $p^{*}_i = (1 - M)/(n - 1)$ for $1 \le i < n$ is a ranked frequency vector with largest
   frequency $M$, and $H(p^{*}) = H_{\max}(M, n)$.
3. For $1/n \le M \le 1$, the vector $p^{**}$ of length $n$ with $p^{**}_i = M$ for
   $i + 1 < \lceil 1/M \rceil$, $p^{**}_i = 1 - (\lceil 1/M \rceil - 1) M$ for
   $i + 1 = \lceil 1/M \rceil$ and $p^{**}_i = 0$ for $i + 1 > \lceil 1/M \rceil$, whose first
   $\lceil 1/M \rceil - 1$ entries are $M$, is a ranked frequency vector with largest
   frequency $M$, and $H(p^{**}) = H_{\min}(M)$. If moreover $M \ge 1/2$, then
   $p^{**}_0 = M$, $p^{**}_1 = 1 - M$ (when $n \ge 2$) and $p^{**}_i = 0$ for $i \ge 2$.
4. The map $M \mapsto H_{\max}(M, n)$ is strictly decreasing on $[1/n, 1]$, and the map
   $M \mapsto H_{\min}(M)$ is strictly decreasing on $(0, 1]$.
5. For every natural number $K$ and real $M$ with $(K - 1) M < 1 \le K M$ (that is,
   $1/K \le M < 1/(K - 1)$ for $K \ge 2$, and $M \ge 1$ for $K = 1$),
   $H_{\min}(M) = (K - 1)\, h(M) + h\bigl(1 - (K - 1) M\bigr)$: on each interval between
   consecutive points where $1/M$ is an integer, $H_{\min}$ is given by one such formula.

So, for every $M \in [1/n, 1]$, $H_{\max}(M, n)$ and $H_{\min}(M)$ are the largest and the
smallest entropy of a ranked frequency vector of length $n$ with largest frequency $M$, and
$H_{\min}$ does not involve $n$.

M. L. Morrison and N. A. Rosenberg, *Mathematical bounds on Shannon entropy given the abundance
of the ith most abundant taxon*, J. Math. Biol. 87 (2023), article 76, define $H$ in
Equation (1), state 2 and the upper bound in 1 as Proposition 1, and 3 and the lower bound in 1
as Proposition 2; A. J. Aw and N. A. Rosenberg, J. Math. Biol. 77 (2018), 711–737, prove both
bounds in 1 for $n \ge 2$ in Corollary 3.16, which these propositions restate. Morrison and
Rosenberg give the vector $(M, 1 - M, 0, \dots, 0)$ for $M \ge 1/2$ after Proposition 2, and,
in their discussion of Figure 1, say that both bounds decrease in the largest frequency, that
the lower bound is piecewise and that it does not depend on $n$ beyond its domain. -/
theorem entropy_bounds_of_largest_entry (n : ℕ) [NeZero n] :
    (∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → Antitone p → ∑ i, p i = 1 →
      1 / n ≤ p 0 ∧ p 0 ≤ 1 ∧
        (⌈1 / p 0⌉ - 1) * negMulLog (p 0) + negMulLog (1 - (⌈1 / p 0⌉ - 1) * p 0) ≤
          ∑ i, negMulLog (p i) ∧
        ∑ i, negMulLog (p i) ≤ negMulLog (p 0) + (n - 1) * negMulLog ((1 - p 0) / (n - 1))) ∧
    (∀ M : ℝ, 1 / n ≤ M → M ≤ 1 → ∀ u : Fin n → ℝ,
      (∀ i, u i = if (i : ℕ) = 0 then M else (1 - M) / (n - 1)) →
      (∀ i, 0 ≤ u i) ∧ Antitone u ∧ ∑ i, u i = 1 ∧ u 0 = M ∧
        ∑ i, negMulLog (u i) = negMulLog M + (n - 1) * negMulLog ((1 - M) / (n - 1))) ∧
    (∀ M : ℝ, 1 / n ≤ M → M ≤ 1 → ∀ g : Fin n → ℝ,
      (∀ i, g i = if ((i : ℕ) : ℤ) + 1 < ⌈1 / M⌉ then M
        else if ((i : ℕ) : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0) →
      (∀ i, 0 ≤ g i) ∧ Antitone g ∧ ∑ i, g i = 1 ∧ g 0 = M ∧
        ∑ i, negMulLog (g i) =
          (⌈1 / M⌉ - 1) * negMulLog M + negMulLog (1 - (⌈1 / M⌉ - 1) * M) ∧
        (1 / 2 ≤ M → ∀ i, g i = if (i : ℕ) = 0 then M else if (i : ℕ) = 1 then 1 - M else 0)) ∧
    StrictAntiOn (fun M : ℝ => negMulLog M + (n - 1) * negMulLog ((1 - M) / (n - 1)))
      (Set.Icc (1 / n) 1) ∧
    StrictAntiOn (fun M : ℝ => (⌈1 / M⌉ - 1) * negMulLog M + negMulLog (1 - (⌈1 / M⌉ - 1) * M))
      (Set.Ioc 0 1) ∧
    (∀ K : ℕ, ∀ M : ℝ, (K - 1) * M < 1 → 1 ≤ K * M →
      (⌈1 / M⌉ - 1) * negMulLog M + negMulLog (1 - (⌈1 / M⌉ - 1) * M) =
        (K - 1) * negMulLog M + negMulLog (1 - (K - 1) * M)) := by
  -- the lower bound is strictly decreasing: the greedy vector for `a` has entries at most
  -- `a < b`, so its entropy `H_min a` exceeds `H_min b`
  have hmin : StrictAntiOn
      (fun M : ℝ => (⌈1 / M⌉ - 1) * negMulLog M + negMulLog (1 - (⌈1 / M⌉ - 1) * M))
      (Set.Ioc 0 1) := by
    intro a ha b hb hab
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ k : ℕ, G k = if (k : ℤ) + 1 < ⌈1 / a⌉ then a
        else if (k : ℤ) + 1 = ⌈1 / a⌉ then 1 - (⌈1 / a⌉ - 1) * a else 0 := ⟨_, fun k => rfl⟩
    obtain ⟨hmem, -, -, hsums, -⟩ := greedy_facts ha.1 ha.2 hG
    obtain ⟨hs1, hsh⟩ := hsums ⌈1 / a⌉₊ le_rfl
    have h := lt_sum_negMulLog hb.1 hb.2 (s := range ⌈1 / a⌉₊)
      (fun k _ => ⟨(hmem k).1, (hmem k).2.trans_lt hab⟩) hs1
    rw [hsh] at h
    exact h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  simp only [hcast]
  refine ⟨fun p hp hanti hsum => ?_, fun M hM hM1 u hu => even_facts hM hM1 hu,
    fun M hM hM1 g hg => ?_, ?_, hmin, fun K M h1 h2 => ?_⟩
  · -- the bounds for a ranked vector
    have hle : ∀ i, p i ≤ p 0 := fun i => hanti (Fin.zero_le i)
    have hp1 : p 0 ≤ 1 := hsum ▸ Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ 0)
    have hn : 1 ≤ ((m + 1 : ℕ) : ℝ) * p 0 := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => hle i
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      exact h
    have hp0 : 0 < p 0 := by
      by_contra h
      have : ((m + 1 : ℕ) : ℝ) * p 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 h)
      linarith
    refine ⟨by rw [div_le_iff₀ hpos, mul_comm]; exact hn, hp1,
      le_sum_negMulLog hp0 (fun i _ => ⟨hp i, hle i⟩) hsum, sum_negMulLog_le hp hsum⟩
  · -- the greedy vector `p**`
    have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ k : ℕ, G k = if (k : ℤ) + 1 < ⌈1 / M⌉ then M
        else if (k : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0 := ⟨_, fun k => rfl⟩
    have hgG : ∀ i, g i = G i := fun i => (hg i).trans (hG i).symm
    obtain ⟨hmem, hanti, hG0, hsums, hhalf⟩ := greedy_facts hM0 hM1 hG
    have hKn : ⌈1 / M⌉₊ ≤ m + 1 := by
      rw [Nat.ceil_le]
      exact (one_div_le hM0 hpos).2 hM
    obtain ⟨hs1, hsh⟩ := hsums (m + 1) hKn
    refine ⟨fun i => by rw [hgG]; exact (hmem i).1, fun i j hij => by
      rw [hgG, hgG]; exact hanti hij, ?_, by rw [hgG]; simpa using hG0, ?_,
      fun h i => by rw [hgG, hhalf h]⟩
    · simp only [hgG]
      rw [Fin.sum_univ_eq_sum_range G (m + 1), hs1]
    · simp only [hgG]
      rw [Fin.sum_univ_eq_sum_range (fun k => negMulLog (G k)) (m + 1), hsh]
  · -- the upper bound is strictly decreasing
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      apply Set.Subsingleton.strictAntiOn
      exact Set.subsingleton_Icc_of_ge (by norm_num)
    · have h2 : 2 ≤ m + 1 := by omega
      intro a ha b hb hab
      have ea := upper_eq_qaryEntropy h2 a
      have eb := upper_eq_qaryEntropy h2 b
      rw [hcast] at ea eb
      simp only [ea, eb]
      have hmem : ∀ x ∈ Set.Icc (1 / ((m + 1 : ℕ) : ℝ)) 1,
          1 - x ∈ Set.Icc 0 (1 - 1 / ((m + 1 : ℕ) : ℝ)) :=
        fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact qaryEntropy_strictMonoOn h2 (hmem b hb) (hmem a ha) (by linarith)
  · -- the piecewise form: `⌈1/M⌉ = K` on `[1/K, 1/(K - 1))`
    have hK : (1 : ℝ) ≤ K := by
      by_contra h
      have hK0 : K = 0 := by
        have : (K : ℝ) < 1 := not_le.1 h
        exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
      rw [hK0, Nat.cast_zero, zero_mul] at h2
      linarith
    have hM0 : 0 < M := by
      by_contra h
      have : (K : ℝ) * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h)
      linarith
    have hceil : ⌈1 / M⌉ = (K : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hM0]; linarith
      · rw [div_le_iff₀ hM0]; linarith
    rw [hceil, Int.cast_natCast]

end MathlibExt.InformationTheory.RankedEntropyBounds
