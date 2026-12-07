/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.CatalanBernstein

/-!
# Catalan polynomial identities after shifting and reflection

Rescale the Catalan identity in Bernstein form by substituting `(x - 1) / x` and
multiplying by `x ^ n`. At zero both sides extend by continuity. Rewrite the Catalan
numbers as quotients of central binomial coefficients to obtain the stated form.
The resulting polynomial has the parity of `n`. Evaluating it at `2 * x - 1` and
its negative gives the reflection about `1 / 2`.
-/

namespace MetaMathlibExt

open Finset

private theorem catalan_eq_central_choose_div (k : ℕ) :
    (catalan k : ℂ) = ((2 * k).choose k : ℂ) / ((k : ℂ) + 1) := by
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [eq_div_iff hk]
  exact_mod_cast (show catalan k * (k + 1) = (2 * k).choose k by
    rw [mul_comm, ← Nat.centralBinom_eq_two_mul_choose]
    exact succ_mul_catalan_eq_centralBinom k)

/-- **A polynomial identity for weighted central binomial coefficients.** For every natural
number $n$ and every complex number $x$,
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \frac{1}{(k+2) 2^k} \binom{2k+2}{k+1} (1-x)^{n-k} =
\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{1}{(k+1) 2^{2k}} \binom{2k}{k} x^{n-2k}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 4 (`integers-2026-A19-cor-4`). -/
public theorem sum_choose_centralBinom_succ_one_sub_pow (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) / (k + 2) / 2 ^ k * ((2 * (k + 1)).choose (k + 1) : ℂ) *
          (1 - x) ^ (n - k) =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / (k + 1) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) * x ^ (n - 2 * k)
  := by
  let lhs (z : ℂ) := ∑ k ∈ range (n + 1),
    (-1) ^ (n - k) * (n.choose k : ℂ) / (k + 2) / 2 ^ k * ((2 * (k + 1)).choose (k + 1) : ℂ) *
      (1 - z) ^ (n - k)
  let rhs (z : ℂ) := ∑ k ∈ range (n / 2 + 1),
    (n.choose (2 * k) : ℂ) / (k + 1) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) * z ^ (n - 2 * k)
  change lhs x = rhs x
  have h : Set.EqOn lhs rhs ({0} : Set ℂ)ᶜ := by
    intro z hz
    have hz' : z ≠ 0 := by simpa using hz
    let y := (z - 1) / z
    have hy : y * z = z - 1 := div_mul_cancel₀ _ hz'
    have hcy : (1 - y) * z = 1 := by rw [sub_mul, one_mul, hy]; ring
    have scale (a b : ℂ) (j : ℕ) (hj : j ≤ n) :
        a ^ j * b ^ (n - j) * z ^ n = (a * z) ^ j * (b * z) ^ (n - j) := by
      have hzsplit : z ^ n = z ^ j * z ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      rw [hzsplit]
      simp only [mul_pow]
      ring
    have hl (j : ℕ) (hj : j ≤ n) : (1 - y) ^ j * y ^ (n - j) * z ^ n = (z - 1) ^ (n - j) := by
      rw [scale _ _ j hj, hcy, hy, one_pow, one_mul]
    have hr (j : ℕ) (hj : j ≤ n) : (1 - y) ^ j * z ^ n = z ^ (n - j) := by
      simpa only [one_pow, mul_one, one_mul, hcy] using scale (1 - y) 1 j hj
    calc
      lhs z = (∑ k ∈ range (n + 1),
          (n.choose k : ℂ) / 2 ^ k * (catalan (k + 1) : ℂ) * (1 - y) ^ k * y ^ (n - k)) *
            z ^ n := by
        dsimp only [lhs]
        rw [sum_mul]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
        calc
          _ = (n.choose k : ℂ) / 2 ^ k * (catalan (k + 1) : ℂ) * (z - 1) ^ (n - k) := by
            rw [catalan_eq_central_choose_div, show z - 1 = -1 * (1 - z) by ring, mul_pow]
            push_cast
            ring
          _ = _ := by rw [← hl k hk']; ring
      _ = (∑ k ∈ range (n / 2 + 1),
          (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * (catalan k : ℂ) * (1 - y) ^ (2 * k)) * z ^ n :=
        congrArg (· * z ^ n) (sum_choose_catalan_succ_one_sub_pow_mul_pow n y)
      _ = rhs z := by
        dsimp only [rhs]
        rw [sum_mul]
        refine sum_congr rfl fun k hk => ?_
        have hk' : 2 * k ≤ n := by have := mem_range.mp hk; omega
        calc
          _ = (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * (catalan k : ℂ) * z ^ (n - 2 * k) := by
            rw [← hr (2 * k) hk']; ring
          _ = _ := by rw [catalan_eq_central_choose_div]; ring
  have hc : x ∈ closure ({0} : Set ℂ)ᶜ := by
    rw [(dense_compl_singleton (0 : ℂ)).closure_eq]
    exact Set.mem_univ _
  exact (h.closure (by unfold lhs; fun_prop) (by unfold rhs; fun_prop)) hc

/-- **Reflection symmetry of the Catalan polynomial sum.** Let $C_m = \binom{2m}{m}/(m+1)$
denote the $m$-th Catalan number. For every natural number $n$ and every complex $x$,
$$\sum_{k=0}^{n} (-1)^{n-k} 2^{-2k} \binom{n}{k} C_{k+1} (1-x)^{n-k} =
\sum_{k=0}^{n} (-1)^k 2^{-2k} \binom{n}{k} C_{k+1} x^{n-k}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 5 (`integers-2026-A19-cor-5`). -/
public theorem sum_catalan_succ_choose_one_sub_pow_symm (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) / 2 ^ (2 * k) * (n.choose k : ℂ) * (catalan (k + 1) : ℂ) *
          (1 - x) ^ (n - k) =
      ∑ k ∈ range (n + 1),
        (-1) ^ k / 2 ^ (2 * k) * (n.choose k : ℂ) * (catalan (k + 1) : ℂ) * x ^ (n - k) := by
  let poly (z : ℂ) := ∑ k ∈ range (n + 1),
    (-1) ^ (n - k) / 2 ^ k * (n.choose k : ℂ) * (catalan (k + 1) : ℂ) * (1 - z) ^ (n - k)
  let centered (z : ℂ) := ∑ k ∈ range (n / 2 + 1),
    (n.choose (2 * k) : ℂ) / (k + 1) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) * z ^ (n - 2 * k)
  have hshift (z : ℂ) : poly z = centered z := by
    dsimp only [poly, centered]
    rw [← sum_choose_centralBinom_succ_one_sub_pow n z]
    refine sum_congr rfl fun k _ => ?_
    rw [catalan_eq_central_choose_div]
    push_cast
    ring
  have hparity (k : ℕ) (hk : k ≤ n) :
      (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
    rw [← pow_add, show n + k = n - k + 2 * k by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  have hreflect (z : ℂ) : poly (-z) = (-1 : ℂ) ^ n * poly z := by
    rw [hshift, hshift]
    dsimp only [centered]
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : 2 * k ≤ n := by have := mem_range.mp hk; omega
    rw [show -z = -1 * z by ring, mul_pow, hparity (2 * k) hkn,
      pow_mul (-1 : ℂ) 2 k, neg_one_sq, one_pow, mul_one]
    ring
  have hscale (k : ℕ) (hk : k ≤ n) :
      (2 : ℂ) ^ n / 2 ^ (2 * k) = 2 ^ (n - k) / 2 ^ k := by
    have hn : (2 : ℂ) ^ n = 2 ^ (n - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hn, two_mul, pow_add]
    exact mul_div_mul_right _ _ (pow_ne_zero k two_ne_zero)
  let z := 2 * x - 1
  have hl : poly z = (2 : ℂ) ^ n * (∑ k ∈ range (n + 1),
      (-1) ^ (n - k) / 2 ^ (2 * k) * (n.choose k : ℂ) * (catalan (k + 1) : ℂ) *
        (1 - x) ^ (n - k)) := by
    dsimp only [poly]
    rw [mul_sum, show 1 - z = 2 * (1 - x) by dsimp only [z]; ring]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_pow]
    calc
      _ = ((2 : ℂ) ^ (n - k) / 2 ^ k) * (-1) ^ (n - k) * (n.choose k : ℂ) *
          (catalan (k + 1) : ℂ) * (1 - x) ^ (n - k) := by ring
      _ = _ := by rw [← hscale k hkn]; ring
  have hr : poly (-z) = (-1 : ℂ) ^ n * ((2 : ℂ) ^ n * (∑ k ∈ range (n + 1),
      (-1) ^ k / 2 ^ (2 * k) * (n.choose k : ℂ) * (catalan (k + 1) : ℂ) * x ^ (n - k))) := by
    dsimp only [poly]
    rw [mul_sum, mul_sum, show 1 - -z = 2 * x by dsimp only [z]; ring]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_pow, hparity k hkn]
    calc
      _ = ((2 : ℂ) ^ (n - k) / 2 ^ k) * (-1) ^ n * (-1) ^ k * (n.choose k : ℂ) *
          (catalan (k + 1) : ℂ) * x ^ (n - k) := by ring
      _ = _ := by rw [← hscale k hkn]; ring
  have h := hreflect z
  rw [hl, hr] at h
  have h₂ : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h₁ : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact (mul_left_cancel₀ h₂ (mul_left_cancel₀ h₁ h)).symm

end MetaMathlibExt
