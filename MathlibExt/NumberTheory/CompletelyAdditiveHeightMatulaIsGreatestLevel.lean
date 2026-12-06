/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile

/-!
# The largest integer at each Matula height

Let `H : ℕ → ℕ` be completely additive on the positive integers and satisfy
`H (nthPrimeOne i) = H i + 1` for every `i ≥ 1`. For every `n ≥ 4`, the largest positive
integer of height `n` is the Gutman–Ivić maximal Matula number `matulaMax n`
(`matula_isGreatest_level`).

Extend the sequence by `V n = 2 ^ n` for `n < 3` and `V n = matulaMax n` for `n ≥ 3`. Then
`p_{V k} ≤ V (k + 1)` for every `k`, so complete additivity reduces the bound `m ≤ V (H m)` to
the supermultiplicativity `V a * V b ≤ V (a + b)`. We prove it by strong induction on `a + b`.
For `4 ≤ a ≤ b`, the ratio `p_N / N` at `N = V (b + j)` is compared with the one at `N = V j`
for each `4 ≤ j < a`, using two elementary bounds for the `N`-th prime `p_N`:
`k (N - 2 ^ k) ≤ 2 p_N`, from `primorial_le_four_pow`, and `p_N ≤ N (⌊log₂ p_N⌋ + 1)`, from
Chebyshev's bound `π(x) ≥ x log 2 / log x`. The comparisons with `j + 8 ≤ a` lose nothing, the
at most seven others lose at most a factor two each, and the four ratios that follow `V b`
make up for these losses.

## References

* Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds, and
  Inverse Growth*, INTEGERS 26 (2026), Article A116, Proposition 5.
-/

namespace MetaMathlibExt

/-! ### Two elementary bounds for the `N`-th prime -/

private theorem f_mono {i j : ℕ} (h : i ≤ j) : nthPrimeOne i ≤ nthPrimeOne j := by
  unfold nthPrimeOne
  exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

private theorem count_succ_f (N : ℕ) (hN : 1 ≤ N) :
    Nat.count Nat.Prime (nthPrimeOne N + 1) = N := by
  simp only [Nat.count_succ, nthPrimeOne_prime N, ↓reduceIte]
  exact count_nthPrimeOne N hN

-- The primes in `(2 ^ k, p_N]` have product at most `p_N# ≤ 4 ^ p_N`.
private theorem lam (N k : ℕ) (hN : 1 ≤ N) : k * (N - 2 ^ k) ≤ 2 * nthPrimeOne N := by
  set p := nthPrimeOne N
  set S := (Finset.range (p + 1)).filter Nat.Prime
  have hS : S.card = N := by
    rw [← Nat.count_eq_card_filter_range]
    exact count_succ_f N hN
  have hsmall : (S.filter (fun q => ¬ 2 ^ k < q)).card ≤ 2 ^ k := by
    calc _ ≤ ((Finset.range (2 ^ k + 1)).erase 0).card := by
          apply Finset.card_le_card
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_range, S] at hq
          simp only [Finset.mem_erase, Finset.mem_range]
          exact ⟨hq.1.2.ne_zero, by omega⟩
      _ = 2 ^ k := by simp
  have hT : N - 2 ^ k ≤ (S.filter (fun q => 2 ^ k < q)).card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun q => 2 ^ k < q)
    omega
  have hprod : (2 ^ k) ^ (S.filter (fun q => 2 ^ k < q)).card ≤ 2 ^ (2 * p) := by
    calc (2 ^ k) ^ (S.filter (fun q => 2 ^ k < q)).card ≤ ∏ q ∈ S.filter (fun q => 2 ^ k < q), q :=
          Finset.pow_card_le_prod _ _ _ fun q hq => (Finset.mem_filter.mp hq).2.le
      _ ≤ ∏ q ∈ S, q :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
            fun q hq _ => (Finset.mem_filter.mp hq).2.one_lt.le
      _ = primorial p := rfl
      _ ≤ 4 ^ p := primorial_le_four_pow p
      _ = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
  rw [← pow_mul] at hprod
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hprod
  calc k * (N - 2 ^ k) ≤ k * (S.filter (fun q => 2 ^ k < q)).card := Nat.mul_le_mul_left k hT
    _ ≤ 2 * p := this

private theorem lam' (N k : ℕ) (hN : 1 ≤ N) (h : k * 2 ^ k ≤ N) :
    (k - 1) * N ≤ 2 * nthPrimeOne N := by
  have := lam N k hN
  rw [Nat.mul_sub] at this
  rw [Nat.sub_one_mul]
  omega

-- Chebyshev's lower bound `π(x) ≥ x log 2 / log x` read at `x = p_N`.
private theorem mu (N : ℕ) (hN : 3 ≤ N) :
    nthPrimeOne N ≤ N * (Nat.log 2 (nthPrimeOne N) + 1) := by
  set p := nthPrimeOne N
  have hp4 : 4 ≤ p := by
    have := f_mono hN
    rw [nthPrimeOne_one_two_three.2.2] at this
    omega
  have hpi : (Nat.primeCounting p : ℝ) = N := by
    rw [Nat.primeCounting, Nat.primeCounting', count_succ_f N (by omega)]
  have h1 := Chebyshev.pi_ge_of_four_le hp4
  rw [hpi, div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < p)))] at h1
  have h2 : Real.log p < (Nat.log 2 p + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_lt_log (by positivity)
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) p
  have hl2 := Real.log_pos one_lt_two
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h3 : (p : ℝ) * Real.log 2 < (N * (Nat.log 2 p + 1) : ℕ) * Real.log 2 := by
    push_cast at h2 ⊢
    nlinarith [mul_lt_mul_of_pos_left h2 hN0]
  exact_mod_cast (lt_of_mul_lt_mul_right h3 hl2.le).le

/-! ### The first values of the prime enumeration -/

private theorem f_eight : nthPrimeOne 8 = 19 := by
  have h := nthPrimeOne_count 19 (by decide)
  rwa [show Nat.count Nat.Prime 19 = 7 by decide] at h

private theorem f_nineteen : nthPrimeOne 19 = 67 := by
  have h := nthPrimeOne_count 67 (by decide)
  rwa [show Nat.count Nat.Prime 67 = 18 by decide] at h

private theorem count_331 : Nat.count Nat.Prime 331 = 66 := by decide +kernel

private theorem f_sixtyseven : nthPrimeOne 67 = 331 := by
  have h := nthPrimeOne_count 331 (by norm_num)
  rwa [count_331] at h

private theorem f_331_ge : 1380 ≤ nthPrimeOne 331 := by
  unfold nthPrimeOne
  apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
  have h := Nat.primeCounting'_add_le (a := 210) (k := 331) (by norm_num) (by norm_num) 1049
  rw [show Nat.totient 210 = 48 by decide] at h
  change Nat.count Nat.Prime (331 + 1049) ≤ Nat.count Nat.Prime 331 + _ at h
  rw [count_331] at h
  norm_num at h
  change Nat.count Nat.Prime 1380 ≤ 330
  omega

private theorem pow_gt_331 (m : ℕ) (hm : 13 ≤ m) : 331 * (m + 1) < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; omega

private theorem f_331_le : nthPrimeOne 331 ≤ 4303 := by
  have h := mu 331 (by norm_num)
  have h2 := Nat.pow_log_le_self 2 (nthPrimeOne_prime 331).ne_zero
  set p := nthPrimeOne 331
  have hlog : Nat.log 2 p ≤ 12 := by
    by_contra hc
    have := pow_gt_331 (Nat.log 2 p) (by omega)
    omega
  calc p ≤ 331 * (Nat.log 2 p + 1) := h
    _ ≤ 4303 := by omega

/-! ### The extended sequence of maximal Matula numbers -/

-- `V n = 2 ^ n` for `n < 3` and `V n = P(n)` for `n ≥ 3`.
private noncomputable def V (n : ℕ) : ℕ := if n < 3 then 2 ^ n else matulaMax n

private theorem V_of_lt {n : ℕ} (h : n < 3) : V n = 2 ^ n := by simp [V, h]

private theorem V_of_ge {n : ℕ} (h : 3 ≤ n) : V n = matulaMax n := by
  simp [V, show ¬ n < 3 by omega]

private theorem V_succ {n : ℕ} (h : 3 ≤ n) : V (n + 1) = nthPrimeOne (V n) := by
  rw [V_of_ge h, V_of_ge (by omega), matulaMax, matulaMax,
    show n + 1 - 3 = (n - 3) + 1 by omega, Function.iterate_succ_apply']

private theorem V_three : V 3 = 8 := by rw [V_of_ge le_rfl]; rfl

private theorem V_four : V 4 = 19 := by rw [V_succ le_rfl, V_three, f_eight]

private theorem V_five : V 5 = 67 := by rw [V_succ (by norm_num), V_four, f_nineteen]

private theorem V_six : V 6 = 331 := by rw [V_succ (by norm_num), V_five, f_sixtyseven]

private theorem V_seven_ge : 1380 ≤ V 7 := by rw [V_succ (by norm_num), V_six]; exact f_331_ge

private theorem V_seven_le : V 7 ≤ 4303 := by rw [V_succ (by norm_num), V_six]; exact f_331_le

private theorem V_ge_eight {n : ℕ} (h : 3 ≤ n) : 8 ≤ V n := by
  induction n, h using Nat.le_induction with
  | base => rw [V_three]
  | succ n hn ih =>
    rw [V_succ hn]
    have := two_mul_lt_nthPrimeOne (show 6 ≤ V n by omega)
    omega

private theorem two_mul_V_le (n : ℕ) : 2 * V n ≤ V (n + 1) := by
  rcases lt_or_ge n 3 with h | h
  · rcases lt_or_ge n 2 with h' | h'
    · rw [V_of_lt h, V_of_lt (by omega), pow_succ]; omega
    · obtain rfl : n = 2 := by omega
      rw [V_of_lt h, V_three]; norm_num
  · rw [V_succ h]
    exact (two_mul_lt_nthPrimeOne (show 6 ≤ V n by have := V_ge_eight h; omega)).le

private theorem V_pos (n : ℕ) : 0 < V n := by
  induction n with
  | zero => rw [V_of_lt (by norm_num)]; norm_num
  | succ n ih => have := two_mul_V_le n; omega

private theorem V_mono : Monotone V :=
  monotone_nat_of_le_succ fun n => by have := two_mul_V_le n; omega

private theorem pow_mul_V_le (n c : ℕ) : 2 ^ c * V n ≤ V (n + c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, ← add_assoc]
    have := two_mul_V_le (n + c)
    nlinarith

private theorem f_V_le (k : ℕ) : nthPrimeOne (V k) ≤ V (k + 1) := by
  rcases lt_or_ge k 3 with h | h
  · obtain ⟨hp₁, hp₂, -⟩ := nthPrimeOne_one_two_three
    have hp₄ : nthPrimeOne 4 = 7 := by
      have h7 := nthPrimeOne_count 7 (by decide)
      rwa [show Nat.count Nat.Prime 7 = 3 by decide] at h7
    interval_cases k
    · rw [V_of_lt (by norm_num), V_of_lt (by norm_num)]; simp [hp₁]
    · rw [V_of_lt (by norm_num), V_of_lt (by norm_num)]; simp [hp₂]
    · rw [V_of_lt (by norm_num), V_three]; simp [hp₄]
  · exact (V_succ h).ge

-- One step of `lam'` along the sequence; it gives the lower bounds for `V 8, …, V 14`.
private theorem V_step (n k : ℕ) (hn : 3 ≤ n) (h : k * 2 ^ k ≤ V n) :
    (k - 1) * V n ≤ 2 * V (n + 1) := by
  rw [V_succ hn]
  exact lam' (V n) k (by have := V_pos n; omega) h

private theorem V_eight_ge : 4140 ≤ V 8 := by
  have := V_step 7 7 (by norm_num) (by have := V_seven_ge; norm_num; omega)
  simp only [Nat.reduceAdd] at this
  have := V_seven_ge
  omega

private theorem V_nine_ge : 14490 ≤ V 9 := by
  have := V_step 8 8 (by norm_num) (by have := V_eight_ge; norm_num; omega)
  simp only [Nat.reduceAdd] at this
  have := V_eight_ge
  omega

private theorem V_ten_ge : 65205 ≤ V 10 := by
  have := V_step 9 10 (by norm_num) (by have := V_nine_ge; norm_num; omega)
  simp only [Nat.reduceAdd] at this
  have := V_nine_ge
  omega

private theorem V_eleven_ge : 358628 ≤ V 11 := by
  have := V_step 10 12 (by norm_num) (by have := V_ten_ge; norm_num; omega)
  simp only [Nat.reduceAdd] at this
  have := V_ten_ge
  omega

private theorem V_twelve_ge : 2331082 ≤ V 12 := by
  have := V_step 11 14 (by norm_num) (by have := V_eleven_ge; norm_num; omega)
  simp only [Nat.reduceAdd] at this
  have := V_eleven_ge
  omega

private theorem V_thirteen_ge : 18648656 ≤ V 13 := by
  have := V_step 12 17 (by norm_num) (by have := V_twelve_ge; norm_num; omega)
  simp only [Nat.reduceAdd] at this
  have := V_twelve_ge
  omega

private theorem V_fourteen_ge : 167837904 ≤ V 14 := by
  have := V_step 13 19 (by norm_num) (by have := V_thirteen_ge; norm_num; omega)
  simp only [Nat.reduceAdd] at this
  have := V_thirteen_ge
  omega

/-! ### Comparing ratios `p_N / N` -/

private theorem pow_gt_quad (m : ℕ) (hm : 9 ≤ m) : (4 * m + 7) * (m + 1) < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; nlinarith

private theorem three_mul_le_pow (L : ℕ) (hL : 4 ≤ L) : 3 * (L + 1) ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L _ ih => rw [pow_succ]; omega

private theorem three_mul_log_le (m : ℕ) (hm : 12 ≤ m) : 3 * (Nat.log 2 m + 1) ≤ m := by
  have h := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  rcases le_or_gt (Nat.log 2 m) 3 with hL | hL
  · omega
  · exact (three_mul_le_pow _ hL).trans h

private theorem growth (N m : ℕ) (hm : 12 ≤ m) (hN : 2 ^ m ≤ N) :
    (m - Nat.log 2 m - 2) * N ≤ 2 * nthPrimeOne N := by
  have h3 := three_mul_log_le m hm
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hk : (m - Nat.log 2 m - 1) * 2 ^ (m - Nat.log 2 m - 1) ≤ N := by
    calc (m - Nat.log 2 m - 1) * 2 ^ (m - Nat.log 2 m - 1)
        ≤ 2 ^ (Nat.log 2 m + 1) * 2 ^ (m - Nat.log 2 m - 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ m := by rw [← pow_add]; congr 1; omega
      _ ≤ N := hN
  have := lam' N (m - Nat.log 2 m - 1) (by have := Nat.one_le_two_pow (n := m); omega) hk
  rwa [show m - Nat.log 2 m - 1 - 1 = m - Nat.log 2 m - 2 by omega] at this

private theorem poly_le (m : ℕ) (hm : 12 ≤ m) :
    1024 * ((2 * m + 3) * (m + 1)) ≤ (m - Nat.log 2 m - 2) ^ 7 := by
  have h3 := three_mul_log_le m hm
  obtain ⟨x, hx⟩ : ∃ x, x = m - Nat.log 2 m - 2 := ⟨_, rfl⟩
  rw [← hx]
  have hx7 : 7 ≤ x := by omega
  have hx3 : 2 * m ≤ 3 * x + 3 := by omega
  have h1 : 7 ^ 5 * x ^ 2 ≤ x ^ 7 := by
    calc 7 ^ 5 * x ^ 2 ≤ x ^ 5 * x ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx7 5)
      _ = x ^ 7 := by ring
  nlinarith

-- If `N' ≥ (2m + 3) 2 ^ (2m + 3)` with `2 ^ m ≤ p_N < 2 ^ (m + 1)`, then `p_N' / N' ≥ p_N / N`.
private theorem good_general (N N' : ℕ) (hN : 3 ≤ N)
    (h : (2 * Nat.log 2 (nthPrimeOne N) + 3) * 2 ^ (2 * Nat.log 2 (nthPrimeOne N) + 3) ≤ N') :
    nthPrimeOne N * N' ≤ nthPrimeOne N' * N := by
  have hmu := mu N hN
  have hN' : 1 ≤ N' := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) h
  have hl := lam' N' _ hN' h
  rw [show 2 * Nat.log 2 (nthPrimeOne N) + 3 - 1 = 2 * (Nat.log 2 (nthPrimeOne N) + 1) by omega,
    mul_assoc] at hl
  have hl' : (Nat.log 2 (nthPrimeOne N) + 1) * N' ≤ nthPrimeOne N' := by omega
  calc nthPrimeOne N * N' ≤ N * (Nat.log 2 (nthPrimeOne N) + 1) * N' :=
        Nat.mul_le_mul_right _ hmu
    _ = N * ((Nat.log 2 (nthPrimeOne N) + 1) * N') := by ring
    _ ≤ N * nthPrimeOne N' := Nat.mul_le_mul_left _ hl'
    _ = nthPrimeOne N' * N := by ring

-- If `N' ≥ N p_N` and `p_N ≥ 2 ^ 9`, then `p_N' / N'` is at least half of `p_N / N`.
private theorem lossy_general (N N' : ℕ) (hN : 3 ≤ N) (hm : 9 ≤ Nat.log 2 (nthPrimeOne N))
    (h : N * nthPrimeOne N ≤ N') :
    nthPrimeOne N * N' ≤ 2 * nthPrimeOne N' * N := by
  have hmu := mu N hN
  have hpow := Nat.pow_log_le_self 2 (nthPrimeOne_prime N).ne_zero
  set p := nthPrimeOne N
  set m := Nat.log 2 p
  have hN4 : 4 * (m + 2) ≤ N := by
    by_contra hc
    have h1 := pow_gt_quad m hm
    have h2 : N * (m + 1) ≤ (4 * m + 7) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hk : (m + 2) * 2 ^ (m + 2) ≤ N' := by
    calc (m + 2) * 2 ^ (m + 2) = 4 * (m + 2) * 2 ^ m := by ring
      _ ≤ N * p := Nat.mul_le_mul hN4 hpow
      _ ≤ N' := h
  have hl := lam' N' (m + 2) (le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hk) hk
  rw [show m + 2 - 1 = m + 1 by omega] at hl
  calc p * N' ≤ N * (m + 1) * N' := Nat.mul_le_mul_right _ hmu
    _ = N * ((m + 1) * N') := by ring
    _ ≤ N * (2 * nthPrimeOne N') := Nat.mul_le_mul_left _ hl
    _ = 2 * nthPrimeOne N' * N := by ring

private theorem log_V_ge {j : ℕ} (hj : 7 ≤ j) : 12 ≤ Nat.log 2 (V (j + 1)) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have := V_mono (show 8 ≤ j + 1 by omega)
  have := V_eight_ge
  norm_num
  omega

private theorem V_chain {j : ℕ} (hj : 7 ≤ j) (t : ℕ) :
    (Nat.log 2 (V (j + 1)) - Nat.log 2 (Nat.log 2 (V (j + 1))) - 2) ^ t * V (j + 1) ≤
      2 ^ t * V (j + 1 + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    set m := Nat.log 2 (V (j + 1))
    have hpow : 2 ^ m ≤ V (j + 1 + t) :=
      (Nat.pow_log_le_self 2 (V_pos _).ne').trans (V_mono (by omega))
    have hg := growth (V (j + 1 + t)) m (log_V_ge hj) hpow
    rw [← V_succ (by omega)] at hg
    calc (m - Nat.log 2 m - 2) ^ (t + 1) * V (j + 1)
        = (m - Nat.log 2 m - 2) * ((m - Nat.log 2 m - 2) ^ t * V (j + 1)) := by ring
      _ ≤ (m - Nat.log 2 m - 2) * (2 ^ t * V (j + 1 + t)) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ t * ((m - Nat.log 2 m - 2) * V (j + 1 + t)) := by ring
      _ ≤ 2 ^ t * (2 * V (j + 1 + t + 1)) := Nat.mul_le_mul_left _ hg
      _ = 2 ^ (t + 1) * V (j + 1 + (t + 1)) := by ring_nf

private theorem good_pair (j N' : ℕ) (hj : 4 ≤ j) (h : V (j + 8) * V j ≤ N') :
    V (j + 1) * N' ≤ nthPrimeOne N' * V j := by
  rcases (show j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j by omega) with rfl | rfl | rfl | hj7
  · simp only [Nat.reduceAdd, V_four, V_five] at h ⊢
    have h1 : 44290558 ≤ N' := by
      have := Nat.mul_le_mul_right 19 V_twelve_ge
      norm_num at this
      omega
    have hl := lam' N' 9 (by omega) (by norm_num; omega)
    omega
  · simp only [Nat.reduceAdd, V_five, V_six] at h ⊢
    have h1 : 1249459952 ≤ N' := by
      have := Nat.mul_le_mul_right 67 V_thirteen_ge
      norm_num at this
      omega
    have hl := lam' N' 11 (by omega) (by norm_num; omega)
    omega
  · simp only [Nat.reduceAdd, V_six] at h ⊢
    have h14 := V_fourteen_ge
    have h7 := V_seven_le
    generalize V 14 = v14 at *
    generalize V 7 = v7 at *
    have hl := lam' N' 27 (by omega) (by norm_num; omega)
    have h2 := Nat.mul_le_mul_right N' h7
    omega
  · have hV := V_succ (show 3 ≤ j by omega)
    have hm := log_V_ge hj7
    have hmu := mu (V j) (by have := V_ge_eight (show 3 ≤ j by omega); omega)
    rw [← hV] at hmu
    set m := Nat.log 2 (V (j + 1))
    have hpow : 2 ^ m ≤ V (j + 1) := Nat.pow_log_le_self 2 (V_pos _).ne'
    have hc := V_chain hj7 7
    have hp := poly_le m hm
    simp only [show j + 1 + 7 = j + 8 by omega] at hc
    have h8 : 8 * ((2 * m + 3) * (m + 1)) * V (j + 1) ≤ V (j + 8) := by
      have := Nat.mul_le_mul_right (V (j + 1)) hp
      nlinarith
    have key : (2 * m + 3) * 2 ^ (2 * m + 3) ≤ N' := by
      calc (2 * m + 3) * 2 ^ (2 * m + 3) = 8 * (2 * m + 3) * (2 ^ m * 2 ^ m) := by ring
        _ ≤ 8 * (2 * m + 3) * (V (j + 1) * (V j * (m + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hpow (hpow.trans hmu))
        _ = 8 * ((2 * m + 3) * (m + 1)) * V (j + 1) * V j := by ring
        _ ≤ V (j + 8) * V j := Nat.mul_le_mul_right _ h8
        _ ≤ N' := h
    have := good_general (V j) N' (by have := V_ge_eight (show 3 ≤ j by omega); omega)
      (by rw [← hV]; exact key)
    rwa [← hV] at this

private theorem lossy_pair (j N' : ℕ) (hj : 4 ≤ j) (h : V (j + 1) * V j ≤ N') :
    V (j + 1) * N' ≤ 2 * nthPrimeOne N' * V j := by
  rcases (show j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j by omega) with rfl | rfl | rfl | hj7
  · simp only [Nat.reduceAdd, V_four, V_five] at h ⊢
    have hl := lam' N' 5 (by omega) (by norm_num; omega)
    omega
  · simp only [Nat.reduceAdd, V_five, V_six] at h ⊢
    have hl := lam' N' 6 (by omega) (by norm_num; omega)
    omega
  · simp only [Nat.reduceAdd, V_six] at h ⊢
    have h7 := V_seven_le
    have h7' := V_seven_ge
    generalize V 7 = v7 at *
    have h1 : 1380 * 331 ≤ N' := le_trans (Nat.mul_le_mul_right _ h7') h
    have hl := lam' N' 14 (by omega) (by norm_num; omega)
    have h2 := Nat.mul_le_mul_right N' h7
    omega
  · have hV := V_succ (show 3 ≤ j by omega)
    have hm := log_V_ge hj7
    rw [hV] at hm h ⊢
    exact lossy_general (V j) N' (by have := V_ge_eight (show 3 ≤ j by omega); omega)
      (by omega) (by rw [mul_comm]; exact h)

/-! ### Supermultiplicativity of the extended sequence -/

private theorem V_ratio {n k c : ℕ} (hn : 3 ≤ n) (hk : k * 2 ^ k ≤ V n) (hc : c = k - 1) :
    c * V n ≤ 2 * V (n + 1) := hc ▸ V_step n k hn hk

private theorem V_ratio_ge {n₀ n k c : ℕ} (h₀ : 3 ≤ n₀) (hn : n₀ ≤ n) (hk : k * 2 ^ k ≤ V n₀)
    (hc : c = k - 1) : c * V n ≤ 2 * V (n + 1) :=
  V_ratio (h₀.trans hn) (hk.trans (V_mono hn)) hc

-- The four factors `p_N / N` following `V b` cover the cost of the lossy comparisons.
private theorem leftover (b : ℕ) (hb : 4 ≤ b) : 19 * 2 ^ min (b - 4) 7 * V b ≤ V (b + 4) := by
  have r7 : 6 * V 7 ≤ 2 * V 8 :=
    V_ratio (k := 7) (by norm_num) (by have := V_seven_ge; norm_num; omega) rfl
  have r8 : 7 * V 8 ≤ 2 * V 9 :=
    V_ratio (k := 8) (by norm_num) (by have := V_eight_ge; norm_num; omega) rfl
  have r9 : 9 * V 9 ≤ 2 * V 10 :=
    V_ratio (k := 10) (by norm_num) (by have := V_nine_ge; norm_num; omega) rfl
  have r10 : 11 * V 10 ≤ 2 * V 11 :=
    V_ratio (k := 12) (by norm_num) (by have := V_ten_ge; norm_num; omega) rfl
  have r11 (n : ℕ) (hn : 11 ≤ n) : 13 * V n ≤ 2 * V (n + 1) :=
    V_ratio_ge (k := 14) (by norm_num) hn (by have := V_eleven_ge; norm_num; omega) rfl
  have r12 (n : ℕ) (hn : 12 ≤ n) : 16 * V n ≤ 2 * V (n + 1) :=
    V_ratio_ge (k := 17) (by norm_num) hn (by have := V_twelve_ge; norm_num; omega) rfl
  have r13 (n : ℕ) (hn : 13 ≤ n) : 18 * V n ≤ 2 * V (n + 1) :=
    V_ratio_ge (k := 19) (by norm_num) hn (by have := V_thirteen_ge; norm_num; omega) rfl
  have r14 (n : ℕ) (hn : 14 ≤ n) : 21 * V n ≤ 2 * V (n + 1) :=
    V_ratio_ge (k := 22) (by norm_num) hn (by have := V_fourteen_ge; norm_num; omega) rfl
  rcases (show b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ 11 ≤ b by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb11
  · have := V_eight_ge
    norm_num [V_four]
    omega
  · have := V_nine_ge
    norm_num [V_five]
    omega
  · have := V_ten_ge
    norm_num [V_six]
    omega
  · norm_num
    omega
  · have := r11 11 le_rfl
    simp only [Nat.reduceAdd] at *
    norm_num
    omega
  · have := r11 11 le_rfl
    have := r12 12 le_rfl
    simp only [Nat.reduceAdd] at *
    norm_num
    omega
  · have := r11 11 le_rfl
    have := r12 12 le_rfl
    have := r13 13 le_rfl
    simp only [Nat.reduceAdd] at *
    norm_num
    omega
  · have h1 := r11 b hb11
    have h2 := r12 (b + 1) (by omega)
    have h3 := r13 (b + 2) (by omega)
    have h4 := r14 (b + 3) (by omega)
    rw [show min (b - 4) 7 = 7 by omega]
    simp only [add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 ⊢
    generalize V b = v0 at *
    generalize V (b + 1) = v1 at *
    generalize V (b + 2) = v2 at *
    generalize V (b + 3) = v3 at *
    generalize V (b + 4) = v4 at *
    norm_num
    omega

private theorem supermul_main (a b : ℕ) (ha : 4 ≤ a) (hab : a ≤ b)
    (IH : ∀ x y, x + y < a + b → V x * V y ≤ V (x + y)) : V a * V b ≤ V (a + b) := by
  have hpair (j : ℕ) (hja : j < a) : V b * V j ≤ V (b + j) := IH b j (by omega)
  obtain ⟨g, hg⟩ : ∃ g, g = max 4 (a - 7) := ⟨_, rfl⟩
  have hg4 : 4 ≤ g := hg ▸ le_max_left _ _
  have hga : g ≤ a := by omega
  -- Comparisons at `j < g` lose nothing.
  have phase1 (t : ℕ) (ht : 4 ≤ t) (htg : t ≤ g) : V (b + 4) * V t ≤ V (b + t) * V 4 := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have ih := ih (by omega)
      have hgood := good_pair t (V (b + t)) ht
        (le_trans (Nat.mul_le_mul_right _ (V_mono (by omega))) (hpair t (by omega)))
      rw [← V_succ (by omega : 3 ≤ b + t)] at hgood
      refine Nat.le_of_mul_le_mul_right ?_ (V_pos t)
      calc V (b + 4) * V (t + 1) * V t = V (b + 4) * V t * V (t + 1) := by ring
        _ ≤ V (b + t) * V 4 * V (t + 1) := Nat.mul_le_mul_right _ ih
        _ = V (t + 1) * V (b + t) * V 4 := by ring
        _ ≤ V (b + t + 1) * V t * V 4 := Nat.mul_le_mul_right _ hgood
        _ = V (b + (t + 1)) * V 4 * V t := by ring_nf
  -- Comparisons at `g ≤ j < a` lose at most a factor two each.
  have phase2 (s : ℕ) (hs : g + s ≤ a) :
      V (b + g) * V (g + s) ≤ 2 ^ s * V (b + (g + s)) * V g := by
    induction s with
    | zero => simp [mul_comm]
    | succ s ih =>
      have ih := ih (by omega)
      have hlossy := lossy_pair (g + s) (V (b + (g + s))) (by omega)
        (le_trans (Nat.mul_le_mul_right _ (V_mono (by omega))) (hpair _ (by omega)))
      rw [← V_succ (by omega : 3 ≤ b + (g + s))] at hlossy
      refine Nat.le_of_mul_le_mul_right ?_ (V_pos (g + s))
      calc V (b + g) * V (g + (s + 1)) * V (g + s)
          = V (b + g) * V (g + s) * V (g + s + 1) := by ring_nf
        _ ≤ 2 ^ s * V (b + (g + s)) * V g * V (g + s + 1) := Nat.mul_le_mul_right _ ih
        _ = 2 ^ s * V g * (V (g + s + 1) * V (b + (g + s))) := by ring
        _ ≤ 2 ^ s * V g * (2 * V (b + (g + s) + 1) * V (g + s)) := Nat.mul_le_mul_left _ hlossy
        _ = 2 ^ (s + 1) * V (b + (g + (s + 1))) * V g * V (g + s) := by ring_nf
  have h1 := phase1 g hg4 le_rfl
  have h2 := phase2 (a - g) (by omega)
  rw [show g + (a - g) = a by omega, show b + a = a + b by omega] at h2
  have h3 := leftover b (by omega)
  have h3' : 19 * 2 ^ (a - g) * V b ≤ V (b + 4) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by norm_num) (by omega)))) h3
  rw [V_four] at h1
  have hpos : 0 < 19 * 2 ^ (a - g) * V g := by have := V_pos g; positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc V a * V b * (19 * 2 ^ (a - g) * V g) = V a * V g * (19 * 2 ^ (a - g) * V b) := by ring
    _ ≤ V a * V g * V (b + 4) := Nat.mul_le_mul_left _ h3'
    _ = V a * (V (b + 4) * V g) := by ring
    _ ≤ V a * (V (b + g) * 19) := Nat.mul_le_mul_left _ h1
    _ = 19 * (V (b + g) * V a) := by ring
    _ ≤ 19 * (2 ^ (a - g) * V (a + b) * V g) := Nat.mul_le_mul_left _ h2
    _ = V (a + b) * (19 * 2 ^ (a - g) * V g) := by ring

private theorem V_supermul (a b : ℕ) : V a * V b ≤ V (a + b) := by
  suffices ∀ s a b, a + b = s → V a * V b ≤ V (a + b) from this _ a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b h
    wlog hab : a ≤ b generalizing a b
    · rw [mul_comm, add_comm]
      exact this b a (by omega) (by omega)
    rcases lt_or_ge a 4 with ha | ha
    · have hVa : V a = 2 ^ a := by
        rcases lt_or_ge a 3 with h3 | h3
        · exact V_of_lt h3
        · obtain rfl : a = 3 := by omega
          rw [V_three]; norm_num
      rw [hVa, add_comm]
      exact pow_mul_V_le b a
    · exact supermul_main a b ha hab fun x y hxy => ih (x + y) (by omega) x y rfl

/-! ### Matula heights -/

private theorem le_V_height {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) (m : ℕ) (hm : 0 < m) : m ≤ V (H m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h₁ : m = 1
    · subst h₁
      rw [hH.map_one, V_of_lt (by norm_num)]
      norm_num
    by_cases hp : m.Prime
    · have hfi := nthPrimeOne_count m hp
      set i := Nat.count Nat.Prime m + 1
      have hi : 1 ≤ i := Nat.succ_pos _
      have him : i < m := by
        have := Nat.add_two_le_nth_prime (i - 1)
        change i - 1 + 2 ≤ nthPrimeOne i at this
        omega
      rw [← hfi, hM i hi]
      exact (f_mono (ih i him hi)).trans (f_V_le (H i))
    · obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have ha₀ : 0 < a := Nat.pos_of_mul_pos_right hm
      have hb₀ : 0 < b := Nat.pos_of_mul_pos_left hm
      rw [hH a b ha₀ hb₀]
      exact (Nat.mul_le_mul (ih a ha ha₀) (ih b hb hb₀)).trans (V_supermul _ _)

private theorem height_matulaMax {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) {n : ℕ} (hn : 4 ≤ n) :
    H (matulaMax n) = n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h₂ : H 2 = 1 := by
      simpa only [nthPrimeOne_one_two_three.1, hH.map_one] using hM 1 le_rfl
    have h₄ : H 4 = 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, hH 2 2 (by norm_num) (by norm_num), h₂]
    have h₈ : H 8 = 3 := by
      rw [show (8 : ℕ) = 2 * 4 from rfl, hH 2 4 (by norm_num) (by norm_num), h₂, h₄]
    rw [matulaMax_four, hM 8 (by norm_num), h₈]
  | succ n hn ih =>
    rw [matulaMax_succ hn, hM _ (by rw [← V_of_ge (by omega)]; exact V_pos n), ih]

/-- **Largest number at a given Matula height.** Write $p_i$ for the $i$-th prime, indexed from
one ($p_1 = 2$), and let $H$ be a function from the natural numbers to themselves that is
completely additive on the positive integers and satisfies $H(p_i) = H(i) + 1$ for every $i \ge 1$
(Matula's height function). Then for every $n \ge 4$ the largest positive integer $m$ with
$H(m) = n$ is the Gutman–Ivić maximal Matula number $P(n)$.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Proposition 5
(`integers-2026-A116-prop-5`). -/
public theorem matula_isGreatest_level {H : ℕ → ℕ} (hH : IsCompletelyAdditiveNat H)
    (hM : ∀ i, 1 ≤ i → H (nthPrimeOne i) = H i + 1) {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {m : ℕ | 0 < m ∧ H m = n} (matulaMax n) := by
  have hV : V n = matulaMax n := V_of_ge (by omega)
  refine ⟨⟨hV ▸ V_pos n, height_matulaMax hH hM hn⟩, ?_⟩
  rintro m ⟨hm, rfl⟩
  rw [← hV]
  exact le_V_height hH hM m hm

end MetaMathlibExt
