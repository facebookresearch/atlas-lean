/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp

/-!
# Tuples with at least `r` coprime pairs

For `k ≥ 2` and `r ≥ 1`, the number of `k`-tuples in `[1, N]^k` with at least `r` coprime pairs
of components is `A'_r N^k + O(N^(k-1) (log N)^(k-1))`, with
`A'_r = ∑_{j=r}^{k(k-1)/2} (-1)^(j-r) C(j-1, r-1) ∑_{|E|=j} A_E`.

A tuple has at most `k(k-1)/2` coprime pairs, so the count is the sum over
`s = r, …, k(k-1)/2` of the counts of tuples with exactly `s` coprime pairs, each of which has the
asymptotic `exactly_coprime_pairs_count_asymp`. The main terms add up to `A'_r N^k` by the
alternating sum `∑_{s=r}^{j} (-1)^(j-s) C(j, s) = (-1)^(j-r) C(j-1, r-1)`, and the error terms
add up to a constant times `N^(k-1) (log N)^(k-1)`.

## References

* László Tóth, *On the Asymptotic Density of k-tuples of Positive Integers with Pairwise
  Non-Coprime Components*, Journal of Integer Sequences 27 (2024), Article 24.8.5, Theorem 11.
-/

open Finset

namespace MetaMathlibExt

namespace AtLeastCoprimePairsCountAsymp

/-- Partial alternating sums of a row of binomial coefficients, from the top:
`∑_{s=j-d}^{j} (-1)^(j-s) C(j, s) = (-1)^d C(j-1, j-1-d)` for `d < j`. -/
private theorem sum_Icc_sub_neg_one_pow_choose (j : ℕ) :
    ∀ d, d < j → ∑ s ∈ Icc (j - d) j, (-1 : ℝ) ^ (j - s) * (j.choose s : ℝ) =
      (-1 : ℝ) ^ d * ((j - 1).choose (j - 1 - d) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hd
    have hsplit : Icc (j - (d + 1)) j = insert (j - (d + 1)) (Icc (j - d) j) := by
      ext s
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega), ih (by omega)]
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, n - d = m + 1 := ⟨n - d - 1, by omega⟩
    have h1 : n + 1 - (n + 1 - (d + 1)) = d + 1 := by omega
    have h2 : n + 1 - (d + 1) = m + 1 := by omega
    have h3 : n + 1 - 1 - d = m + 1 := by omega
    have h4 : n + 1 - 1 - (d + 1) = m := by omega
    have h0 : n + 1 - 1 = n := by omega
    rw [h1, h2, h3, h4, h0, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

/-- `∑_{s=r}^{j} (-1)^(j-s) C(j, s) = (-1)^(j-r) C(j-1, r-1)` for `1 ≤ r ≤ j`. -/
private theorem sum_Icc_neg_one_pow_choose {r j : ℕ} (hr : 1 ≤ r) (hrj : r ≤ j) :
    ∑ s ∈ Icc r j, (-1 : ℝ) ^ (j - s) * (j.choose s : ℝ) =
      (-1 : ℝ) ^ (j - r) * ((j - 1).choose (r - 1) : ℝ) := by
  have h := sum_Icc_sub_neg_one_pow_choose j (j - r) (by omega)
  rwa [show j - (j - r) = r by omega, show j - 1 - (j - r) = r - 1 by omega] at h

end AtLeastCoprimePairsCountAsymp

open AtLeastCoprimePairsCountAsymp in
/-- **Asymptotic count of $k$-tuples with at least $r$ coprime pairs.** Let $k \ge 2$ and
$r \ge 1$. For a set $E$ of pairs $(a, b)$ with $1 \le a < b \le k$, let $A_E$ be the coprimality
density of the graph on $\{1, \dots, k\}$ with edge set $E$, and put
$$C'_{k,r} = \sum_{j=r}^{k(k-1)/2} (-1)^{j-r} \binom{j-1}{r-1} \sum_{|E| = j} A_E,$$
where the inner sum runs over all sets $E$ of exactly $j$ such pairs. Then there is a real
constant $C$ such that for every integer $N \ge 2$, the number of tuples
$(n_1, \dots, n_k) \in \{1, \dots, N\}^k$ with $\gcd(n_a, n_b) = 1$ for at least $r$ pairs
$a < b$ differs from $C'_{k,r} N^k$ by at most $C N^{k-1} (\log N)^{k-1}$.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 11 (`jis-2024-24.8.5-thm-11`). -/
public theorem at_least_coprime_pairs_count_asymp {k : ℕ} (hk : 2 ≤ k) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
            fun n => r ≤ coprimePairCount n).card -
          (∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℝ) ^ (j - r) * ((j - 1).choose (r - 1) : ℝ) *
            ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
              coprimalityDensity E) * (N : ℝ) ^ k|
        ≤ C * (N : ℝ) ^ (k - 1) * Real.log N ^ (k - 1) := by
  classical
  choose C hC using fun s => exactly_coprime_pairs_count_asymp hk s
  refine ⟨∑ s ∈ Icc r (k * (k - 1) / 2), C s, fun N hN => ?_⟩
  set K := k * (k - 1) / 2 with hK
  set T := Fintype.piFinset (fun _ : Fin k => Icc 1 N) with hT
  set S : ℕ → ℝ := fun j => ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
    coprimalityDensity E with hS
  -- every tuple has at most `K` coprime pairs
  have hle : ∀ n : Fin k → ℕ, coprimePairCount n ≤ K := by
    intro n
    calc coprimePairCount n ≤ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).card :=
          card_filter_le _ _
      _ = K := by simp [hK, Fintype.card_product_filter_lt, Nat.choose_two_right]
  -- the count splits by the exact number of coprime pairs
  have hcount : ((T.filter fun n => r ≤ coprimePairCount n).card : ℝ) =
      ∑ s ∈ Icc r K, ((T.filter fun n => coprimePairCount n = s).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := coprimePairCount) (t := Icc r K)
      (fun n hn => mem_Icc.mpr ⟨(mem_filter.mp (mem_coe.mp hn)).2, hle n⟩)]
    push_cast
    refine sum_congr rfl fun s hs => ?_
    congr 2
    ext n
    simp only [mem_filter, mem_Icc] at hs ⊢
    constructor
    · rintro ⟨⟨hn, -⟩, h⟩
      exact ⟨hn, h⟩
    · rintro ⟨hn, h⟩
      exact ⟨⟨hn, h ▸ hs.1⟩, h⟩
  -- the main terms add up
  have hmain : ∑ j ∈ Icc r K, (-1 : ℝ) ^ (j - r) * ((j - 1).choose (r - 1) : ℝ) * S j =
      ∑ s ∈ Icc r K, ∑ j ∈ Icc s K, (-1 : ℝ) ^ (j - s) * (j.choose s : ℝ) * S j := by
    rw [sum_comm' (t' := Icc r K) (s' := fun j => Icc r j)
      (h := fun s j => by simp only [mem_Icc]; omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_mul, sum_Icc_neg_one_pow_choose hr (mem_Icc.mp hj).1]
  rw [hcount, hmain, sum_mul, ← sum_sub_distrib]
  calc _ ≤ ∑ s ∈ Icc r K, |((T.filter fun n => coprimePairCount n = s).card : ℝ) -
          (∑ j ∈ Icc s K, (-1 : ℝ) ^ (j - s) * (j.choose s : ℝ) * S j) * (N : ℝ) ^ k| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Icc r K, C s * (N : ℝ) ^ (k - 1) * Real.log N ^ (k - 1) :=
        sum_le_sum fun s _ => hC s N hN
    _ = _ := by rw [sum_mul, sum_mul]

end MetaMathlibExt
