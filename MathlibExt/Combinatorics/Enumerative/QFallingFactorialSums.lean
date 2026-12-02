/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomials
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Lagrange

/-!
# Sums of `q`-powers times `q`-falling factorials

For real `q > 0` with `q ≠ 1`, write `[x] = (q^x - 1)/(q - 1)` (`MetaMathlibExt.qBracket`) and
`[x]_m = [x][x-1]⋯[x-m+1]` for the `q`-falling factorial. The main result,
`MetaMathlibExt.sum_qpow_mul_qFalling`, is Farhi's closed form
`∑_{i<N} q^{ir} [i]_k = (∑_{ℓ<r} q^{(r-ℓ-1)N + (ℓ+1)k} [r-1]_ℓ / [k+r]_{ℓ+1}) [N]_{k+1}`
for natural numbers `r ≥ 1`, `k` and `N`.

For the same bases `q`, `MetaMathlibExt.qpow_div_qFalling_partial_fractions` decomposes
`q^(kx)/[x]_{k+1}` into fractions with denominators `[x-i]`, where `k` is a natural number
and `x` is real and avoids the nodes `0, …, k`. Lagrange interpolation in `q^x` gives the
coefficient of `1/[x-i]` as `q^{ik}` divided by the product of the bracket differences
`[i-j]` over `j ≠ i` in `0, …, k`. Reversing the positive factors and extracting the sign and
power of `q` from the negative factors gives the formula.

## Proof

Write `F(N)` for the right-hand side. Then `F(0) = 0` because `[0]_{k+1}` has the factor
`[0] = 0`, and the sum telescopes once `F(i+1) - F(i) = q^{ir} [i]_k` is known. Splitting
`[i+1]` off `[i+1]_{k+1}` and `[i-k]` off `[i]_{k+1}` reduces this to an identity between the
inner sums, which telescopes in `ℓ`: with `x = q^i` and
`D_ℓ = q^{ℓk} [r-1]_ℓ / [k+r]_ℓ · x^{r-ℓ}`, the `ℓ`-th term equals `D_ℓ - D_{ℓ+1}`, while
`D_0 = x^r` and `D_r = 0` because `[r-1]_r` has the factor `[0] = 0`.

## References

* Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended Carlitz
  q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Propositions 2.14 and 2.16.
  The partial fractions are derived in equations (2.18)–(2.19), pp. 23–24.
  https://math.colgate.edu/~integers/aa85/aa85.pdf
-/

namespace MetaMathlibExt

open Finset Polynomial

private theorem qBracket_as_quotient {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x : ℝ) :
    qBracket q x = (q ^ x - 1) / (q - 1) := by
  simpa only [sub_zero, Real.rpow_zero, one_mul] using qBracket_sub hq0 hq1 x 0

namespace sum_qpow_mul_qFalling

variable {q : ℝ}

/-- For real `q > 0` with `q ≠ 1`, the `q`-analogue `[n]` of a positive natural number `n` is
nonzero. -/
private theorem qBracket_natCast_ne_zero (hq0 : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    qBracket q n ≠ 0 := by
  have hpow : q ^ n ≠ 1 := fun h => hq1 ((pow_eq_one_iff_of_nonneg hq0.le hn).mp h)
  rw [qBracket_as_quotient hq0 hq1, Real.rpow_natCast]
  exact div_ne_zero (sub_ne_zero.mpr hpow) (sub_ne_zero.mpr hq1)

/-- The `ℓ`-th term of the closed form, evaluated at `i + 1` against `[i+1]` minus its value at
`i` against `[i-k]`, is `D_ℓ - D_{ℓ+1}`, where `D_ℓ = q^{ℓk} [r-1]_ℓ / [k+r]_ℓ · (q^i)^{r-ℓ}`. -/
private theorem term_eq (hq0 : 0 < q) (hq1 : q ≠ 1) {r k l : ℕ} (hl : l < r) (i : ℕ) :
    q ^ ((r - l - 1) * (i + 1) + (l + 1) * k) *
          (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
          (∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
          qBracket q ((i : ℝ) + 1) -
        q ^ ((r - l - 1) * i + (l + 1) * k) * (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
          (∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
          qBracket q ((i : ℝ) - k) =
      q ^ (l * k) * (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
          (∏ j ∈ range l, qBracket q (((k + r : ℕ) : ℝ) - j)) * (q ^ i) ^ (r - l) -
        q ^ ((l + 1) * k) * (∏ j ∈ range (l + 1), qBracket q ((r : ℝ) - 1 - j)) /
          (∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
          (q ^ i) ^ (r - (l + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = l + 1 + m := ⟨r - (l + 1), by omega⟩
  have hB : ∏ j ∈ range l, qBracket q (((k + (l + 1 + m) : ℕ) : ℝ) - j) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    have hjl : j < l := mem_range.mp hj
    rw [← Nat.cast_sub (by omega)]
    exact qBracket_natCast_ne_zero hq0 hq1 (by omega)
  have hlast := qBracket_natCast_ne_zero hq0 hq1 (n := k + m + 1) (by omega)
  -- Split off the last factors of `[r-1]_{ℓ+1}` and `[k+r]_{ℓ+1}` and write every bracket with
  -- a natural argument as a quotient of natural powers of `q`.
  rw [prod_range_succ, prod_range_succ]
  have e1 : l + 1 + m - l - 1 = m := by omega
  have e2 : l + 1 + m - l = m + 1 := by omega
  have e3 : l + 1 + m - (l + 1) = m := by omega
  have e4 : ((l + 1 + m : ℕ) : ℝ) - 1 - (l : ℝ) = (m : ℕ) := by push_cast; ring
  have e5 : ((k + (l + 1 + m) : ℕ) : ℝ) - (l : ℝ) = (k + m + 1 : ℕ) := by push_cast; ring
  have e6 : (i : ℝ) + 1 = (i + 1 : ℕ) := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  generalize (∏ j ∈ range l, qBracket q (((l + 1 + m : ℕ) : ℝ) - 1 - j)) = A
  generalize (∏ j ∈ range l, qBracket q (((k + (l + 1 + m) : ℕ) : ℝ) - j)) = B at hB ⊢
  simp only [qBracket_as_quotient hq0 hq1, Real.rpow_sub hq0, Real.rpow_natCast] at hlast ⊢
  have hpow : q ^ (k + m + 1) - 1 ≠ 0 := (div_ne_zero_iff.mp hlast).1
  field_simp
  ring

end sum_qpow_mul_qFalling

open sum_qpow_mul_qFalling in
/-- **Sums of $q^{ir}$ times $q$-falling factorials.** Let $q > 0$ with $q \ne 1$, let
$[x] = (q^x - 1)/(q - 1)$, and write $[x]_m = [x][x-1]\cdots[x-m+1]$ for the $q$-falling factorial
(with $[x]_0 = 1$). Then for all natural numbers $r \ge 1$, $k$ and $N$,
$$\sum_{i=0}^{N-1} q^{ir} [i]_k = \left(\sum_{\ell=0}^{r-1}
\frac{q^{(r-\ell-1)N + (\ell+1)k} \, [r-1]_\ell}{[k+r]_{\ell+1}}\right) [N]_{k+1}.$$

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Proposition 2.14
(`integers-2026-A85-prop-2-14`). -/
public theorem sum_qpow_mul_qFalling (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) (r k N : ℕ)
    (hr : 0 < r) :
    ∑ i ∈ range N, q ^ (i * r) * ∏ j ∈ range k, qBracket q ((i : ℝ) - j) =
      (∑ l ∈ range r, q ^ ((r - l - 1) * N + (l + 1) * k) *
          (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
            ∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
        ∏ j ∈ range (k + 1), qBracket q ((N : ℝ) - j) := by
  -- `F n` is the right-hand side at `N = n`; the sum telescopes against it.
  let F : ℕ → ℝ := fun n => (∑ l ∈ range r, q ^ ((r - l - 1) * n + (l + 1) * k) *
      (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
        ∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) *
    ∏ j ∈ range (k + 1), qBracket q ((n : ℝ) - j)
  have hF0 : F 0 = 0 := by
    have h0 : ∏ j ∈ range (k + 1), qBracket q (((0 : ℕ) : ℝ) - j) = 0 :=
      prod_eq_zero (mem_range.mpr k.succ_pos) (by simp [qBracket_zero])
    simp only [F, h0, mul_zero]
  have hstep (i : ℕ) :
      F (i + 1) - F i = q ^ (i * r) * ∏ j ∈ range k, qBracket q ((i : ℝ) - j) := by
    have hsucc : ∏ j ∈ range (k + 1), qBracket q (((i + 1 : ℕ) : ℝ) - j) =
        (∏ j ∈ range k, qBracket q ((i : ℝ) - j)) * qBracket q ((i : ℝ) + 1) := by
      rw [prod_range_succ']
      push_cast
      simp only [add_sub_add_right_eq_sub, sub_zero]
    have hAr : ∏ j ∈ range r, qBracket q ((r : ℝ) - 1 - j) = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.sub_lt hr one_pos))
        (by rw [Nat.cast_pred hr, sub_self, qBracket_zero])
    -- The inner sums telescope in `ℓ` (`term_eq`), from `D_0 = (q^i)^r` down to `D_r = 0`.
    have htel := sum_range_sub' (fun l => q ^ (l * k) *
      (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
        (∏ j ∈ range l, qBracket q (((k + r : ℕ) : ℝ) - j)) * (q ^ i) ^ (r - l)) r
    beta_reduce at htel
    rw [← sum_congr rfl fun l hl => term_eq hq0 hq1 (mem_range.mp hl) i, sum_sub_distrib,
      ← sum_mul, ← sum_mul] at htel
    simp only [hAr, prod_range_zero, Nat.sub_zero, mul_zero, zero_div, zero_mul, sub_zero,
      div_one, mul_one, pow_zero, one_mul] at htel
    simp only [F]
    rw [hsucc, prod_range_succ (fun j : ℕ => qBracket q ((i : ℝ) - j)) k, pow_mul]
    linear_combination (∏ j ∈ range k, qBracket q ((i : ℝ) - j)) * htel
  change _ = F N
  rw [← sub_zero (F N), ← hF0, ← sum_range_sub F N]
  exact sum_congr rfl fun i _ => (hstep i).symm

private theorem qBracket_ne_zero_of_ne {q x : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (hx : x ≠ 0) :
    qBracket q x ≠ 0 := by
  rw [qBracket_as_quotient hq0 hq1]
  refine div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr hq1)
  rwa [← Real.rpow_zero q, ne_eq, Real.rpow_right_inj hq0 hq1]

private theorem qBracket_zero_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x : ℝ) :
    qBracket q (0 - x) = (-1 / q ^ x) * qBracket q x := by
  rw [qBracket_sub hq0 hq1, Real.rpow_zero, qBracket_as_quotient hq0 hq1]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hq0 x), sub_ne_zero.mpr hq1]
  ring

private noncomputable def qFactorial (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, qBracket q ((j : ℝ) + 1)

private theorem qFactorial_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    qFactorial q n ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  rw [← Nat.cast_one, ← Nat.cast_add]
  exact sum_qpow_mul_qFalling.qBracket_natCast_ne_zero hq0 hq1 (Nat.succ_ne_zero j)

-- Split the deleted product at `i`, and reverse the factors below `i`.
private theorem qBracket_prod_erase {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {k i : ℕ} (hi : i ≤ k) :
    ∏ j ∈ (range (k + 1)).erase i, qBracket q ((i : ℝ) - j) =
      qFactorial q i * ((-1 : ℝ) ^ (k - i) / q ^ (∑ j ∈ range (k - i + 1), j) *
        qFactorial q (k - i)) := by
  have hsplit : (range (k + 1)).erase i = range i ∪ Ico (i + 1) (k + 1) := by
    ext j
    simp only [mem_erase, mem_union, mem_range, mem_Ico]
    omega
  have hd : Disjoint (range i) (Ico (i + 1) (k + 1)) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    have := mem_range.mp hj
    have := (mem_Ico.mp hj').1
    omega
  rw [hsplit, prod_union hd, prod_Ico_eq_prod_range, Nat.add_sub_add_right]
  congr 1
  · rw [qFactorial, ← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · simp_rw [Nat.cast_add, Nat.cast_one, show ∀ j : ℝ, (i : ℝ) - (i + 1 + j) = 0 - (j + 1)
      by intro j; ring, qBracket_zero_sub hq0 hq1]
    have hpow (j : ℕ) : q ^ ((j : ℝ) + 1) = q ^ (j + 1) := by
      rw [← Nat.cast_succ, Real.rpow_natCast]
    simp_rw [hpow]
    rw [prod_mul_distrib, prod_div_distrib, prod_const, card_range, prod_pow_eq_pow_sum,
      sum_range_succ', add_zero, qFactorial]

private theorem triangular_exponent {k i : ℕ} (hi : i ≤ k) :
    i * k + (∑ j ∈ range (k - i + 1), j) = (k ^ 2 + k) / 2 + (i ^ 2 - i) / 2 := by
  have hk : (k + 1) * ((k + 1) - 1) = k ^ 2 + k := by simp; ring
  have hi' : i * (i - 1) = i ^ 2 - i := by rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
  have hsumk := sum_range_id_mul_two (k + 1)
  have hsumi := sum_range_id_mul_two i
  have hsumki := sum_range_id_mul_two (k - i + 1)
  rw [hk] at hsumk
  rw [hi'] at hsumi
  rw [Nat.add_sub_cancel] at hsumki
  have hpoly : (k + 1) * k + i * (i - 1) = 2 * (i * k) + (k - i + 1) * (k - i) := by
    rw [hi', show (k + 1) * k = k ^ 2 + k by ring]
    have hi'' : i ≤ i ^ 2 := by simpa only [pow_two] using Nat.le_mul_self i
    have hsub := Nat.sub_add_cancel hi''
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left]
    nlinarith only [hsub]
  rw [hi', show (k + 1) * k = k ^ 2 + k by ring] at hpoly
  omega

private theorem interpolated_qpow {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (k : ℕ) (x : ℝ)
    (hx : ∀ i : ℕ, i ≤ k → x ≠ i) :
    q ^ ((k : ℝ) * x) / ∏ j ∈ range (k + 1), qBracket q (x - j) =
      ∑ i ∈ range (k + 1), (q ^ i) ^ k /
        (∏ j ∈ (range (k + 1)).erase i, qBracket q ((i : ℝ) - j)) / qBracket q (x - i) := by
  let v (i : ℕ) : ℝ := q ^ i
  let s := range (k + 1)
  have hv : Function.Injective v := by
    intro i j hij
    apply Nat.cast_injective (R := ℝ)
    apply (Real.rpow_right_inj hq0 hq1).mp
    simpa only [Real.rpow_natCast] using hij
  have hdegree : ((X : ℝ[X]) ^ k).degree < s.card := by
    rw [degree_X_pow]
    simpa only [s, card_range, Nat.cast_withBot, WithBot.coe_lt_coe] using Nat.lt_succ_self k
  have hpoly := congrArg (eval (q ^ x)) (Lagrange.eq_interpolate hv.injOn hdegree)
  simp only [Lagrange.interpolate_eq_sum, eval_finsetSum, eval_mul, eval_C, eval_prod,
    eval_sub, eval_X, eval_pow] at hpoly
  have hratio (i j : ℕ) :
      (q ^ x - v j) / (v i - v j) = qBracket q (x - j) / qBracket q ((i : ℝ) - j) := by
    rw [qBracket_sub hq0 hq1, qBracket_sub hq0 hq1,
      div_div_div_cancel_right₀ (mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hq0 _))
        (sub_ne_zero.mpr hq1))]
    simp only [v, Real.rpow_natCast]
  have hnx (j : ℕ) (hj : j ∈ s) : qBracket q (x - j) ≠ 0 :=
    qBracket_ne_zero_of_ne hq0 hq1 (sub_ne_zero.mpr (hx j (Nat.le_of_lt_succ (mem_range.mp hj))))
  change _ / (∏ j ∈ s, _) = ∑ i ∈ s, _
  rw [mul_comm, Real.rpow_mul_natCast hq0.le, hpoly, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← div_eq_mul_inv]
  rw [show v i ^ k / (∏ j ∈ s.erase i, (v i - v j)) * (∏ j ∈ s.erase i, (q ^ x - v j)) =
      v i ^ k * ((∏ j ∈ s.erase i, (q ^ x - v j)) / (∏ j ∈ s.erase i, (v i - v j))) by ring,
    ← prod_div_distrib, ← prod_erase_mul s (fun j => qBracket q (x - j)) hi]
  simp_rw [hratio]
  rw [prod_div_distrib]
  have hn : (∏ j ∈ s.erase i, qBracket q (x - j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => hnx j (mem_of_mem_erase hj)
  have hni : (∏ j ∈ s.erase i, qBracket q ((i : ℝ) - j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => qBracket_ne_zero_of_ne hq0 hq1
      (sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hj).1.symm))
  change v i ^ k * _ / _ =
    v i ^ k / (∏ j ∈ s.erase i, qBracket q ((i : ℝ) - j)) / qBracket q (x - i)
  field_simp [hn, hni, hnx i hi]

/-- **Partial fraction decomposition of $q^{kx}$ over a $q$-falling factorial.** Let $q > 0$ with
$q \ne 1$, let $[x] = (q^x - 1)/(q - 1)$, write $[m]! = [1][2]\cdots[m]$ (with $[0]! = 1$) and
$\binom{k}{i}_q = [k]!/([i]!\,[k-i]!)$. Then for every natural number $k$ and every real number
$x \notin \{0, 1, \dots, k\}$,
$$\frac{q^{kx}}{[x][x-1]\cdots[x-k]} = \frac{1}{[k]!} \sum_{i=0}^{k} (-1)^{k-i} \binom{k}{i}_q
\frac{q^{(k^2+k)/2 + (i^2-i)/2}}{[x-i]}.$$

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Proposition 2.16
(`integers-2026-A85-prop-2-16`). -/
public theorem qpow_div_qFalling_partial_fractions (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (k : ℕ) (x : ℝ) (hx : ∀ i : ℕ, i ≤ k → x ≠ i) :
    q ^ ((k : ℝ) * x) / ∏ j ∈ range (k + 1), qBracket q (x - j) =
      (∏ j ∈ range k, qBracket q ((j : ℝ) + 1))⁻¹ * ∑ i ∈ range (k + 1),
        (-1 : ℝ) ^ (k - i) *
          ((∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) /
            ((∏ j ∈ range i, qBracket q ((j : ℝ) + 1)) *
              ∏ j ∈ range (k - i), qBracket q ((j : ℝ) + 1))) *
          q ^ ((k ^ 2 + k) / 2 + (i ^ 2 - i) / 2) / qBracket q (x - i) := by
  rw [interpolated_qpow hq0 hq1 k x hx, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik := Nat.le_of_lt_succ (mem_range.mp hi)
  change _ = (qFactorial q k)⁻¹ *
    ((-1 : ℝ) ^ (k - i) * (qFactorial q k / (qFactorial q i * qFactorial q (k - i))) *
      q ^ ((k ^ 2 + k) / 2 + (i ^ 2 - i) / 2) / qBracket q (x - i))
  rw [qBracket_prod_erase hq0 hq1 hik, ← triangular_exponent hik, pow_add, pow_mul]
  have hsign : (-1 : ℝ) ^ (k - i) * (-1 : ℝ) ^ (k - i) = 1 := by
    rw [← mul_pow]
    norm_num
  have hs : (-1 : ℝ) ^ (k - i) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hix : qBracket q (x - i) ≠ 0 := qBracket_ne_zero_of_ne hq0 hq1 (sub_ne_zero.mpr (hx i hik))
  field_simp [qFactorial_ne_zero hq0 hq1, hq0.ne', hix, hs]
  linear_combination -hsign

end MetaMathlibExt
