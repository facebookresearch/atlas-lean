/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Carry decomposition for shifted sums of Laurent constant terms

Split the shifts at the first carry out of the last base-`p` digit. Below the split,
use the small-last-digit congruence. Above it, the carry increments `m`, replaces
its trailing block of `p - 1` digits by zeros, and leaves a new last digit.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  INTEGERS 26 (2026), A22, Lemma 1 (pp. 9–10) and Proposition 4 (pp. 8–9).
  [Paper](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  [DOI: 10.5281/zenodo.18305088](https://doi.org/10.5281/zenodo.18305088).
-/

namespace MetaMathlibExt

open LaurentPolynomial

/-- **Constant coefficient of the zeroth power.** For any integer coefficients the zeroth
power of the linear Laurent polynomial has constant coefficient `1`. -/
public theorem linearLaurent_pow_zero_coeff_zero (α β γ : ℤ) :
    (linearLaurent α β γ ^ 0).coeff 0 = 1 := by
  simp [AddMonoidAlgebra.one_def, -single_eq_C_mul_T]

/-- The digit product for a nonzero exponent begins with its least significant digit. -/
private theorem constantTerm_append_digit (α β γ : ℤ) {p : ℕ} (hp : p.Prime) (u d : ℕ)
    (hd : d < p) :
    let a := fun r : ℕ => (linearLaurent α β γ ^ r).coeff 0
    a (u * p + d) ≡ a u * a d [ZMOD p] := by
  intro a
  have digits (v : ℕ) : a v ≡ ((p.digits v).map a).prod [ZMOD p] :=
    (constantTerm_linearLaurent_pow_digits α β γ 0 0 p v hp).1
  by_cases hz : u * p + d = 0
  · have hu : u = 0 := (Nat.mul_eq_zero.mp (by omega : u * p = 0)).resolve_right hp.ne_zero
    have hd' : d = 0 := by omega
    simp [hu, hd', a, linearLaurent_pow_zero_coeff_zero]
  have hdiv : (u * p + d) / p = u := by
    rw [Nat.mul_comm u p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hd, Nat.add_zero]
  have hmod : (u * p + d) % p = d := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
  have h := digits (u * p + d)
  rw [Nat.digits_eq_cons_digits_div hp.one_lt hz, hdiv, hmod, List.map_cons, List.prod_cons,
    mul_comm (a d)] at h
  exact h.trans ((digits u).symm.mul_right _)

/-- **Digit decomposition of shifted sums of constant terms modulo a prime.** Let $\alpha, \beta,
\gamma$ be integers with $\alpha \ne 0$ or $\gamma \ne 0$, let $a_r$ be the constant term of
$(\alpha x^{-1} + \beta + \gamma x)^r$, let $p$ be a prime, let $h < p$ be a natural number, let
$c_0, c_1, \ldots$ be integers, and let $b_r = \sum_{i=0}^{h} c_i a_{r+i}$. Let $q, k$ be natural
numbers, let $m, n_0 < p$ be natural numbers with $m \ne p - 1$, put
$n = ((qp + m) p^k + p^k - 1) p + n_0$ (in base $p$: the digits of $q$, then $m$, then $k$ digits
$p - 1$, then $n_0$), and let $C = \min(h, p - n_0 - 1)$. Then
$$b_n \equiv a_q \Big( a_m a_{p-1}^k \sum_{i=0}^{C} c_i a_{n_0+i} +
a_{m+1} \sum_{i=p-n_0}^{h} c_i a_{i-(p-n_0)} \Big) \pmod p,$$
where the last sum is empty when $h < p - n_0$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Lemma 1. -/
public theorem constantTermLinearCombination_digit_decomposition
    (α β γ : ℤ) (hdegree : α ≠ 0 ∨ γ ≠ 0) (c : ℕ → ℤ)
    (h p q m k n₀ n : ℕ) (hp : p.Prime) (hph : h < p)
    (hm : m < p) (hn₀ : n₀ < p) (hmne : m ≠ p - 1)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + n₀) :
    let a := fun r : ℕ => (linearLaurent α β γ ^ r).coeff 0
    let b := fun r : ℕ => ∑ i ∈ Finset.range (h + 1), c i * a (r + i)
    let C := min h (p - n₀ - 1)
    b n ≡ a q *
      (a m * a (p - 1) ^ k *
          (∑ i ∈ Finset.range (C + 1), c i * a (n₀ + i)) +
        a (m + 1) *
          (∑ i ∈ Finset.Icc (p - n₀) h, c i * a (i - (p - n₀))))
      [ZMOD p] := by
  intro a b C
  have hCh : C ≤ h := min_le_left ..
  have hCp : C ≤ p - n₀ - 1 := min_le_right ..
  -- The initial segment ends before any carry, even when it is the entire range.
  have hlow := (constantTermLinearCombination_small_last_digit α β γ hdegree c
    C p q m k n₀ n hp (hCh.trans_lt hph) hm hn₀ hmne (by omega) hn).1
  have hdisj : Disjoint (Finset.range (C + 1)) (Finset.Icc (p - n₀) h) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hi' := Finset.mem_range.mp hi
    have hj' := (Finset.mem_Icc.mp hj).1
    omega
  have hunion : Finset.range (C + 1) ∪ Finset.Icc (p - n₀) h = Finset.range (h + 1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    dsimp [C]
    omega
  -- After the carry, the trailing block consists of zero digits.
  have hzero (v j : ℕ) : a (v * p ^ j) ≡ a v [ZMOD p] := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Nat.mul_assoc]
      exact (by
        simpa only [Nat.add_zero, a, linearLaurent_pow_zero_coeff_zero, mul_one] using
          constantTerm_append_digit α β γ hp (v * p ^ j) 0 hp.pos :
          a (v * p ^ j * p) ≡ a (v * p ^ j) [ZMOD p]).trans ih
  let u := (q * p + m + 1) * p ^ k
  have hpow : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hu : (q * p + m) * p ^ k + (p ^ k - 1) + 1 = u := by
    dsimp only [u]
    rw [Nat.add_one_mul]
    omega
  have hhigh : a u ≡ a q * a (m + 1) [ZMOD p] :=
    (hzero _ _).trans (constantTerm_append_digit α β γ hp q (m + 1) (by omega))
  have hcarry : (∑ i ∈ Finset.Icc (p - n₀) h, c i * a (n + i)) ≡ a q * a (m + 1) *
      (∑ i ∈ Finset.Icc (p - n₀) h, c i * a (i - (p - n₀))) [ZMOD p] := by
    rw [Finset.mul_sum]
    apply Int.ModEq.sum
    intro i hi
    have ⟨hstart, hend⟩ := Finset.mem_Icc.mp hi
    have hi' : n₀ + i = p + (i - (p - n₀)) := by omega
    have hshift : n + i = u * p + (i - (p - n₀)) := by
      rw [hn, Nat.add_assoc, hi', ← Nat.add_assoc, ← Nat.add_one_mul, hu]
    rw [hshift]
    have hd : i - (p - n₀) < p := by omega
    have hterm : a (u * p + (i - (p - n₀))) ≡
        a q * a (m + 1) * a (i - (p - n₀)) [ZMOD p] :=
      (constantTerm_append_digit α β γ hp u _ hd).trans (hhigh.mul_right _)
    simpa only [mul_left_comm] using hterm.mul_left (c i)
  dsimp only [b]
  rw [← hunion, Finset.sum_union hdisj]
  simpa only [mul_add, mul_assoc] using hlow.add hcarry

end MetaMathlibExt
