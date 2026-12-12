/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.CostLemma
public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Numerics

/-!
# The Park–Pham iteration

The proof of B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*
(arXiv:2306.12576v1), §2.2 and §2.3 (`L = 6`), for a single sampling probability, written as an
induction on the number of rounds instead of an argument about a random process: each round
replaces `H` by its small minimal fragments against a fresh `(1 - (1 - q) ^ L)`-biased subset,
halving the bound on set sizes.

* `KahnKalai.cost_mul_one_sub_upProb_le`: after `k` rounds, for a family of sets of size less
  than `2 ^ k`, `c_q(H) (1 - P) ≤ σ_L(k) P`, where `P` is the probability that a
  `(1 - (1 - q) ^ (L k))`-biased subset contains a member of `H`.
* `KahnKalai.half_lt_upProb_of_half_lt_cost`: if `H` is `r`-bounded and not `q`-small, a
  `p`-biased subset with `p ≥ 6 q log₂(2r)` contains a member of `H` with probability greater
  than `1 / 2`.
-/

@[expose] public section

namespace KahnKalai

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For `q ∈ (0, 1)`, the sampling probability `1 - (1 - q) ^ n` lies in `[0, 1]`. -/
private theorem one_sub_pow_mem {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 ≤ 1 - (1 - q) ^ n ∧ 1 - (1 - q) ^ n ≤ 1 := by
  have h0 : 0 ≤ (1 - q) ^ n := pow_nonneg (by linarith) n
  have h1 : (1 - q) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  constructor <;> linarith

/-- **The `k`-round estimate.** Let $L \ge 1$ be a natural number, $q \in (0, 1)$, and let every
member of $H$ have at most $2^k - 1$ elements. With $\rho = 1 - (1 - q)^{Lk}$ and
$P = \Pr_\rho[W \supseteq S \text{ for some } S \in H]$,
$$c_q(H)\,(1 - P) \le \sigma_L(k)\, P,$$
where $\sigma_L(k) = \sum_{i < k} \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} / L^j$
(`errorSum L k`). -/
theorem cost_mul_one_sub_upProb_le (L : ℕ) (hL : 1 ≤ L) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) (H : Finset (Finset X)) (hH : ∀ S ∈ H, S.card ≤ 2 ^ k - 1) :
    cost q H * (1 - upProb (1 - (1 - q) ^ (L * k)) H) ≤
      errorSum L k * upProb (1 - (1 - q) ^ (L * k)) H := by
  have hsig : ∀ k, 0 ≤ errorSum L k := fun k => sum_nonneg fun i _ => roundError_nonneg L i
  induction k generalizing H with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, sub_self, upProb_zero]
    split_ifs with h
    · simp [errorSum]
    · have hH0 : H = ∅ := by
        refine eq_empty_of_forall_notMem fun S hS => h ?_
        have hS0 : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 (hH S hS))
        exact hS0 ▸ hS
      subst hH0
      simp [cost_empty hq0.le]
  | succ k ih =>
    set r := 1 - (1 - q) ^ L with hr
    set ρ := 1 - (1 - q) ^ (L * k) with hρ
    obtain ⟨hr0, hr1⟩ := one_sub_pow_mem hq0 hq1 L
    obtain ⟨hρ0, hρ1⟩ := one_sub_pow_mem hq0 hq1 (L * k)
    have hsplit : 1 - (1 - q) ^ (L * (k + 1)) = 1 - (1 - r) * (1 - ρ) := by
      rw [hr, hρ, Nat.mul_succ, pow_add]
      ring
    rw [hsplit]
    set f : Finset X → ℝ := fun W => if ∃ S ∈ H, S ⊆ W then 1 else 0 with hf
    set Q : Finset X → ℝ := fun A => ∑ B, bweight ρ B * f (A ∪ B) with hQ
    have hP : upProb (1 - (1 - r) * (1 - ρ)) H = ∑ A, bweight r A * Q A := by
      rw [upProb_eq_sum]
      refine (sum_bweight_union r ρ f).trans (sum_congr rfl fun A _ => ?_)
      rw [hQ, mul_sum]
      exact sum_congr rfl fun B _ => by ring
    have hf0 : ∀ W, 0 ≤ f W := fun W => by
      simp only [hf]
      split_ifs <;> norm_num
    have hf1 : ∀ W, f W ≤ 1 := fun W => by
      simp only [hf]
      split_ifs <;> norm_num
    have hQ0 : ∀ A, 0 ≤ Q A := fun A =>
      sum_nonneg fun B _ => mul_nonneg (bweight_nonneg hρ0 hρ1 B) (hf0 _)
    have hQ1 : ∀ A, Q A ≤ 1 := fun A =>
      calc Q A ≤ ∑ B, bweight ρ B :=
            sum_le_sum fun B _ => mul_le_of_le_one_right (bweight_nonneg hρ0 hρ1 B) (hf1 _)
        _ = 1 := sum_bweight ρ
    have hfQ : ∀ A, f A ≤ Q A := fun A => by
      by_cases hA : ∃ S ∈ H, S ⊆ A
      · have hfB : ∀ B, f (A ∪ B) = 1 := fun B => by
          obtain ⟨S, hS, hSA⟩ := hA
          simp only [hf]
          rw [ite_eq_left ⟨S, hS, hSA.trans subset_union_left⟩]
        have hQA : Q A = 1 := by simp only [hQ, hfB, mul_one, sum_bweight]
        rw [hQA]
        exact hf1 A
      · simp only [hf, ite_eq_right hA]
        exact hQ0 A
    have hPQ : ∀ A, upProb ρ (smallFragments (2 ^ k) H A) ≤ Q A := fun A => by
      rw [upProb_eq_sum]
      refine sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ (bweight_nonneg hρ0 hρ1 B)
      split_ifs with hB
      · obtain ⟨T, hT, hTB⟩ := hB
        have hfB : f (A ∪ B) = 1 := by
          simp only [hf]
          rw [ite_eq_left (exists_subset_union_of_mem_smallFragments hT hTB)]
        exact hfB.ge
      · exact hf0 _
    have hpt : ∀ A, cost q H * (1 - Q A) ≤
        errorSum L k * Q A + cost q (largeFragments (2 ^ k) H A) := fun A => by
      have hc := cost_le_small_add_large hq0.le (2 ^ k) H A
      have hih := ih (smallFragments (2 ^ k) H A) fun S hS =>
        Nat.le_sub_one_of_lt (card_lt_of_mem_smallFragments hS)
      have hc' := cost_nonneg hq0.le (smallFragments (2 ^ k) H A)
      have hcL := cost_nonneg hq0.le (largeFragments (2 ^ k) H A)
      have hP' := hPQ A
      have hQ0A := hQ0 A
      have hQ1A := hQ1 A
      have hs := hsig k
      nlinarith [mul_nonneg hc' (sub_nonneg.2 hP'), mul_nonneg hcL hQ0A,
        mul_nonneg hs (sub_nonneg.2 hP'), mul_le_mul_of_nonneg_right hc (sub_nonneg.2 hQ1A)]
    have hsum := sum_le_sum fun A (_ : A ∈ univ) =>
      mul_le_mul_of_nonneg_left (hpt A) (bweight_nonneg hr0 hr1 A)
    have hw := sum_bweight (X := X) r
    have hLHS : ∑ A, bweight r A * (cost q H * (1 - Q A)) =
        cost q H * (1 - ∑ A, bweight r A * Q A) :=
      calc ∑ A, bweight r A * (cost q H * (1 - Q A))
          = ∑ A, (cost q H * bweight r A - cost q H * (bweight r A * Q A)) :=
            sum_congr rfl fun A _ => by ring
        _ = cost q H * ∑ A, bweight r A - cost q H * ∑ A, bweight r A * Q A := by
            rw [sum_sub_distrib, mul_sum, mul_sum]
        _ = cost q H * (1 - ∑ A, bweight r A * Q A) := by rw [hw]; ring
    have hRHS : ∑ A, bweight r A * (errorSum L k * Q A + cost q (largeFragments (2 ^ k) H A)) =
        errorSum L k * ∑ A, bweight r A * Q A +
          ∑ A, bweight r A * cost q (largeFragments (2 ^ k) H A) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun A _ => by ring
    have hcl : ∑ W, bweight r W * cost q (largeFragments (2 ^ k) H W) ≤
        upProb r H * roundError L k :=
      sum_bweight_mul_cost_largeFragments_le L hL hq0 hq1 (2 ^ (k + 1) - 1) (2 ^ k) H hH
    have hup : upProb r H ≤ ∑ A, bweight r A * Q A := by
      rw [upProb_eq_sum]
      exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hfQ A) (bweight_nonneg hr0 hr1 A)
    have hup' := mul_le_mul_of_nonneg_right hup (roundError_nonneg L k)
    have hsig1 : errorSum L (k + 1) = errorSum L k + roundError L k := by
      simp only [errorSum, sum_range_succ]
    rw [hP, hsig1, add_mul]
    rw [hLHS, hRHS] at hsum
    linarith

/-- **The uniform Park–Pham bound for finite families** (Park–Vondrák, §2.3, `L = 6`). Let
$q \in (0, 1)$, $r \ge 1$, and let every member of $H$ have at most $r$ elements. If
$c_q(H) > 1/2$ ($H$ is not $q$-small) and $6 q \log_2(2r) \le p \le 1$, then a $p$-biased random
subset contains a member of $H$ with probability greater than $1/2$. -/
theorem half_lt_upProb_of_half_lt_cost {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℕ} (hr : 1 ≤ r)
    (H : Finset (Finset X)) (hH : ∀ S ∈ H, S.card ≤ r) (hcost : 1 / 2 < cost q H)
    {p : ℝ} (hp : 6 * q * Real.logb 2 (2 * r) ≤ p) (hp1 : p ≤ 1) :
    1 / 2 < upProb p H := by
  set k := Nat.log 2 r + 1 with hk
  set ρ := 1 - (1 - q) ^ (6 * k) with hρ
  obtain ⟨hρ0, hρ1⟩ := one_sub_pow_mem hq0 hq1 (6 * k)
  have hH' : ∀ S ∈ H, S.card ≤ 2 ^ k - 1 := fun S hS =>
    (hH S hS).trans (le_two_pow_log_succ_sub_one r)
  have hmain := cost_mul_one_sub_upProb_le 6 (by norm_num) hq0 hq1 k H hH'
  have hP0 := upProb_nonneg hρ0 hρ1 H
  have hsig := errorSum_six_le_half k
  have hhalf : 1 / 2 < upProb ρ H := by
    by_contra hle
    replace hle := not_lt.1 hle
    nlinarith [mul_le_mul_of_nonneg_right hsig hP0]
  have hρle : ρ ≤ 6 * k * q := by
    have h := one_sub_one_sub_pow_le (q := q) (by linarith) (6 * k)
    push_cast at h
    linarith
  have hklog := log_succ_le_logb hr
  rw [← hk] at hklog
  have hρp : ρ ≤ p := by nlinarith
  exact hhalf.trans_le (upProb_mono hρ0 hρp hp1 H)

end KahnKalai
