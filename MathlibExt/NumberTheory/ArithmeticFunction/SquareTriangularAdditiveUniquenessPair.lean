/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.SquareTriangularSmallSquares

/-!
# Squares and triangular numbers as an additive uniqueness pair

Let `t_v = v (v + 1) / 2` be the `v`-th triangular number. A complex-valued multiplicative
arithmetic function `f` with `f (u ^ 2 + t_v) = f (u ^ 2) + f t_v` for all positive integers `u`
and `v` is the identity.

## Main results

* `MetaMathlibExt.multiplicative_sq_triangular_additive_eq_id`: such an `f` satisfies `f n = n`
  for every natural number `n`.

## Implementation notes

The proof follows Kim and Park's. The values `f 1, …, f 10` come from the additivity at small
`u` and `v` and from multiplicativity on coprime factors. For `N ≥ 11`, assume `f n = n` for
`0 < n < N`:
* an even `N = 2 ^ d m` with `m > 1` odd is the product of the coprime factors `2 ^ d` and `m`,
  both below `N`, and `N = 2 ^ d` is a square, handled by Lemma 2
  (`multiplicative_sq_triangular_additive_sq`), or an odd power of two;
* for an odd `N`, the even number `M` among `(3 N ± 1) / 2` satisfies `f M = M` in the same way,
  and with `c = M - N` the identity `c ^ 2 + N c = c M`, in which `N c` is a triangular number,
  gives `f N = N`.

An odd power `2 ^ (2 k - 1)` is handled as in the paper's Lemma 3, under the bound
`2 ^ k ≤ N - 2`: that proof takes `f (2 ^ (2 k)) = 2 ^ (2 k)` from Lemma 2, which needs
`2 ^ k ≤ N - 2`, while the paper states the lemma under `2 k ≤ N - 2`. The theorem uses it only
where `2 ^ k ≤ N - 2` holds. The paper reduces to prime powers `N = p ^ s`; the split by the
parity of `N` used here covers the same cases, since its argument for odd `p` uses only that `N`
is odd.

## References

* Mingyu Kim and Poo-Sung Park, *An Additive Uniqueness Pair of Sets for Multiplicative
  Functions: Squares and Triangular Numbers*, INTEGERS 26 (2026), Article A103.
-/

namespace MetaMathlibExt

open ArithmeticFunction

-- The paper's Lemma 3 under the bound `2 ^ k ≤ N - 2` that its proof uses.
private theorem two_pow_odd_of_two_pow_le (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hadd : ∀ u v : ℕ, 0 < u → 0 < v →
      f (u ^ 2 + v * (v + 1) / 2) = f (u ^ 2) + f (v * (v + 1) / 2))
    (N : ℕ) (hN : 4 ≤ N) (hlt : ∀ n : ℕ, 1 ≤ n → n ≤ N - 1 → f n = n)
    (k : ℕ) (hk : 0 < k) (hkN : 2 ^ k ≤ N - 2) :
    f (2 ^ (2 * k - 1)) = ((2 ^ (2 * k - 1) : ℕ) : ℂ) := by
  generalize ha : 2 ^ (2 * k - 1) = a
  have hsq : (2 ^ k) ^ 2 = 2 * a := by
    rw [← ha, ← pow_mul, ← pow_succ']
    congr 1
    omega
  have hapos : 0 < a := by rw [← ha]; positivity
  have h1 : f 1 = 1 := hf.map_one
  have h3 : f 3 = 3 := by simpa using hlt 3 (by norm_num) (by omega)
  have h2a : f (2 * a) = ((2 * a : ℕ) : ℂ) := by
    rw [← hsq]
    exact_mod_cast multiplicative_sq_triangular_additive_sq f hf hadd N (by omega) hlt (2 ^ k)
      Nat.one_le_two_pow hkN
  -- `2 a + 1 = (2 ^ k) ^ 2 + t_1` and `2 a + 3 = (2 ^ k) ^ 2 + t_2`
  have hA : f (2 * a + 1) = f (2 * a) + f 1 := by
    simpa [hsq] using hadd (2 ^ k) 1 (by positivity) one_pos
  have hB : f (2 * a + 3) = f (2 * a) + f 3 := by
    simpa [hsq] using hadd (2 ^ k) 2 (by positivity) two_pos
  -- `(2 ^ k) ^ 2 + t_{2a} = a (2 a + 3)` and `t_{2a} = a (2 a + 1)`
  have htri : 2 * a * (2 * a + 1) / 2 = a * (2 * a + 1) := by
    rw [show 2 * a * (2 * a + 1) = 2 * (a * (2 * a + 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  have hC := hadd (2 ^ k) (2 * a) (by positivity) (by omega)
  rw [htri, hsq, show 2 * a + a * (2 * a + 1) = a * (2 * a + 3) by ring] at hC
  have hodd : ∀ b : ℕ, Odd b → Nat.Coprime a b := fun b hb ↦ by
    rw [← ha]
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hb)
  rw [hf.map_mul_of_coprime (hodd _ ⟨a + 1, by ring⟩),
    hf.map_mul_of_coprime (hodd _ (odd_two_mul_add_one a)), hA, hB, h2a, h1, h3] at hC
  push_cast at hC ⊢
  linear_combination hC / 2

-- The values `f 0, f 1, …, f 10`.
private theorem eq_self_of_le_ten (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hadd : ∀ u v : ℕ, 0 < u → 0 < v →
      f (u ^ 2 + v * (v + 1) / 2) = f (u ^ 2) + f (v * (v + 1) / 2))
    (n : ℕ) (hn : n ≤ 10) : f n = n := by
  have h1 : f 1 = 1 := hf.map_one
  have h2 : f 2 = 2 := by
    have h := hadd 1 1 one_pos one_pos
    norm_num [h1] at h
    linear_combination h
  have h4 : f 4 = f 1 + f 3 := by simpa using hadd 1 2 one_pos two_pos
  have h5 : f 5 = f 4 + f 1 := by simpa using hadd 2 1 two_pos one_pos
  have h7 : f 7 = f 4 + f 3 := by simpa using hadd 2 2 two_pos two_pos
  have h10 : f 10 = f 4 + f 6 := by simpa using hadd 2 3 two_pos (by norm_num)
  have h6 : f 6 = f 2 * f 3 := by
    simpa using hf.map_mul_of_coprime (show Nat.Coprime 2 3 by decide)
  have h10' : f 10 = f 2 * f 5 := by
    simpa using hf.map_mul_of_coprime (show Nat.Coprime 2 5 by decide)
  have h3 : f 3 = 3 := by
    rw [h6, h2, h4, h1] at h10
    rw [h5, h4, h2, h1] at h10'
    linear_combination h10' - h10
  have h4' : f 4 = 4 := by rw [h4, h1, h3]; norm_num
  have h5' : f 5 = 5 := by rw [h5, h4', h1]; norm_num
  have h6' : f 6 = 6 := by rw [h6, h2, h3]; norm_num
  have h7' : f 7 = 7 := by rw [h7, h4', h3]; norm_num
  have h10'' : f 10 = 10 := by rw [h10', h2, h5']; norm_num
  -- `12 = 3 ^ 2 + t_2` and `24 = 3 ^ 2 + t_5`
  have h9 : f 9 = 9 := by
    have h := hadd 3 2 (by norm_num) two_pos
    have h12 : f 12 = f 4 * f 3 := by
      simpa using hf.map_mul_of_coprime (show Nat.Coprime 4 3 by decide)
    norm_num [h12, h4', h3] at h
    linear_combination -h
  have h8 : f 8 = 8 := by
    have h := hadd 3 5 (by norm_num) (by norm_num)
    have h24 : f 24 = f 3 * f 8 := by
      simpa using hf.map_mul_of_coprime (show Nat.Coprime 3 8 by decide)
    have h15 : f 15 = f 3 * f 5 := by
      simpa using hf.map_mul_of_coprime (show Nat.Coprime 3 5 by decide)
    norm_num [h24, h15, h9, h3, h5'] at h
    linear_combination h / 3
  interval_cases n <;> simp [h1, h2, h3, h4', h5', h6', h7', h8, h9, h10'']

/-- **Squares and triangular numbers are an additive uniqueness pair.** Let $t_v = v(v + 1)/2$
denote the $v$-th triangular number. If $f$ is a complex-valued multiplicative arithmetic
function with $f(u^2 + t_v) = f(u^2) + f(t_v)$ for all positive integers $u$ and $v$, then
$f(n) = n$ for every natural number $n$.

Source: Mingyu Kim and Poo-Sung Park, *An Additive Uniqueness Pair of Sets for
Multiplicative Functions: Squares and Triangular Numbers*, INTEGERS 26 (2026), Article A103,
Theorem 1 (`integers-2026-A103-thm-1`). -/
public theorem multiplicative_sq_triangular_additive_eq_id
    (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hadd : ∀ u v : ℕ, 0 < u → 0 < v →
      f (u ^ 2 + v * (v + 1) / 2) = f (u ^ 2) + f (v * (v + 1) / 2)) :
    ∀ n : ℕ, f n = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN10 : N ≤ 10
    · exact eq_self_of_le_ten f hf hadd N hN10
    replace hN10 : 11 ≤ N := by omega
    have hlt : ∀ n : ℕ, 1 ≤ n → n ≤ N - 1 → f n = n := fun n _ hn ↦ ih n (by omega)
    -- powers of two up to `2 N`
    have hpow : ∀ d : ℕ, 2 ^ d ≤ 2 * N → f (2 ^ d) = ((2 ^ d : ℕ) : ℂ) := by
      intro d hd
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simpa using hf.map_one
        have hsq : (2 ^ j) ^ 2 ≤ 2 * N := by rwa [← pow_mul, Nat.mul_comm j 2]
        have hle : 2 ^ j + 2 ≤ N := by nlinarith
        rw [show 2 ^ (2 * j) = (2 ^ j) ^ 2 by rw [← pow_mul, Nat.mul_comm j 2]]
        exact_mod_cast multiplicative_sq_triangular_additive_sq f hf hadd N (by omega) hlt (2 ^ j)
          Nat.one_le_two_pow (Nat.le_sub_of_add_le hle)
      · have hsq : (2 ^ (j + 1)) ^ 2 ≤ 4 * N := by
          rw [← pow_mul, show (j + 1) * 2 = 2 * j + 1 + 1 by ring, pow_succ]
          linarith
        have hle : 2 ^ (j + 1) + 2 ≤ N := by nlinarith
        have h := two_pow_odd_of_two_pow_le f hf hadd N (by omega) hlt (j + 1) (by omega)
          (Nat.le_sub_of_add_le hle)
        rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at h
    -- even numbers up to `2 N - 2`
    have heven : ∀ x : ℕ, Even x → 2 ≤ x → x + 2 ≤ 2 * N → f x = x := by
      intro x hx hx2 hxN
      obtain ⟨d, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := x) (by omega)
      rcases (show m = 1 ∨ 3 ≤ m by obtain ⟨r, rfl⟩ := hm; omega) with rfl | hm3
      · simpa using hpow d (by omega)
      have hd : 2 ≤ 2 ^ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp only [pow_zero, one_mul] at hx
          exact absurd hx (Nat.not_even_iff_odd.2 hm)
        · exact Nat.le_self_pow hd.ne' 2
      have hmN : m + 1 ≤ N := by nlinarith [Nat.mul_le_mul_right m hd]
      have hdN : 2 ^ d + 1 ≤ N := by nlinarith [Nat.mul_le_mul_left (2 ^ d) hm3]
      rw [hf.map_mul_of_coprime (Nat.Coprime.pow_left d (Nat.coprime_two_left.2 hm)),
        hlt _ Nat.one_le_two_pow (Nat.le_sub_of_add_le hdN), hlt m (by omega)
          (Nat.le_sub_of_add_le hmN), Nat.cast_mul]
    rcases Nat.even_or_odd N with hev | hodd
    · exact heven N hev (by omega) (by omega)
    -- `N` odd: with `c = M - N`, where `M` is the even number among `(3 N ± 1) / 2`, the number
    -- `N c` is triangular and `c ^ 2 + N c = c (N + c)`.
    have key : ∀ c v : ℕ, 1 ≤ c → c + 2 ≤ N → 0 < v → v * (v + 1) / 2 = N * c →
        Nat.Coprime N c → Even (N + c) → f N = N := by
      intro c v hc hcN hv htri hcop hNc
      have hM : f (N + c) = ((N + c : ℕ) : ℂ) := heven (N + c) hNc (by omega) (by omega)
      have hsq : f (c ^ 2) = (c : ℂ) ^ 2 :=
        multiplicative_sq_triangular_additive_sq f hf hadd N (by omega) hlt c hc (by omega)
      have hfc : f c = c := hlt c hc (by omega)
      have h := hadd c v hc hv
      rw [htri, hf.map_mul_of_coprime hcop, hsq, hfc,
        show c ^ 2 + N * c = c * (N + c) by ring,
        hf.map_mul_of_coprime (Nat.coprime_add_self_right.2 hcop.symm), hfc, hM] at h
      have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
      push_cast at h
      apply mul_right_cancel₀ hc0
      linear_combination -h
    obtain ⟨q, hq⟩ := hodd
    rcases Nat.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · -- `N = 4 r + 1`: `c = (N + 1) / 2 = 2 r + 1` and `N c = t_N`
      refine key (2 * r + 1) N (by omega) (by omega) (by omega) ?_ ?_ ⟨3 * r + 1, by omega⟩
      · rw [show N + 1 = 2 * (2 * r + 1) by omega,
          show N * (2 * (2 * r + 1)) = 2 * (N * (2 * r + 1)) by ring,
          Nat.mul_div_cancel_left _ two_pos]
      · exact Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩
          (Nat.coprime_self_add_right.2 (Nat.coprime_one_right N))
    · -- `N = 4 r + 3`: `c = (N - 1) / 2 = 2 r + 1` and `N c = t_{N - 1}`
      refine key (2 * r + 1) (N - 1) (by omega) (by omega) (by omega) ?_ ?_
        ⟨3 * r + 2, by omega⟩
      · rw [show N - 1 + 1 = N by omega, show N - 1 = 2 * (2 * r + 1) by omega,
          show 2 * (2 * r + 1) * N = 2 * (N * (2 * r + 1)) by ring,
          Nat.mul_div_cancel_left _ two_pos]
      · exact Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩
          ((Nat.coprime_self_sub_right (by omega : 1 ≤ N)).2 (Nat.coprime_one_right N))

end MetaMathlibExt
