/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial

/-!
# Digit congruences for constant terms of Laurent polynomial powers

For a prime `p` and a Laurent polynomial supported in the interval from `-1` to `1`, appending
a base-`p` digit to the exponent multiplies the constant term modulo `p` by its digit factor.
Iterating gives the product over all digits, including for the central trinomial coefficients.

## Main statements

* `generalizedMotzkin_zero_digit_below_prime_minus_two`: for prime `p > 2` with nonzero
  discriminant and nonvanishing trinomial digits modulo `p`, a last digit below `p - 2`
  determines whether the Motzkin number vanishes modulo `p`.
* `centralTrinomial_prime_minus_one_sq`: the square of the central trinomial coefficient at
  index `p - 1` is `1` modulo `p` when the discriminant is nonzero modulo `p`.
* `prime_dvd_motzkin_prime_minus_two_iff`: a prime `p` divides the Motzkin number at index
  `p - 2` exactly when `p ≡ 1 [MOD 3]`.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  [INTEGERS 26 (2026), Article A22](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  pp. 1–18, Proposition 4 (pp. 8–9), Lemma 1 (pp. 9–10), Corollary 3 (p. 11), and the
  nonvanishing observation following Corollary 3 (p. 12).
* Joel A. Henningsen and Armin Straub, *Generalized Lucas congruences and linear p-schemes*,
  Advances in Applied Mathematics 141 (2022), Article 102409, 20 pp., Corollary 3.1,
  cited by Kohen for the digit-product congruence. https://doi.org/10.1016/j.aam.2022.102409
* The block append laws generalize `res_mul_pow_add` and `res_pow_sub_one` from
  `MathlibExt.Combinatorics.Enumerative.A005717ZeroDensity`.
-/

namespace MetaMathlibExt

open LaurentPolynomial

/-- **Laurent polynomials of degree at most one.** For integers $\alpha, \beta, \gamma$, this is the
Laurent polynomial $\alpha x^{-1} + \beta + \gamma x$ with integer coefficients.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Lemma 1. The degree-one hypotheses of Lemma 1 are imposed on the
coefficients in the statements that use this polynomial. -/
@[expose] public noncomputable def linearLaurent (α β γ : ℤ) : LaurentPolynomial ℤ :=
  C α * T (-1) + C β + C γ * T 1

open Polynomial in
-- In the middle coefficient, a power from the expanded factor has index divisible by p.
-- The other factor has degree at most 2*d, so its index must be d.
private theorem middleCoeff_append_digit {p : ℕ} (hp : p.Prime)
    (P : (ZMod p)[X]) (hP : P.natDegree ≤ 2) (u d : ℕ) (hd : d < p) :
    (P ^ (u * p + d)).coeff (u * p + d) = (P ^ u).coeff u * (P ^ d).coeff d := by
  let : Fact p.Prime := ⟨hp⟩
  have hdeg : (P ^ d).natDegree ≤ 2 * d := by
    simpa only [Nat.mul_comm] using natDegree_pow_le_of_le d hP
  rw [pow_add, pow_mul, ← ZMod.expand_card, mul_comm (expand (ZMod p) p (P ^ u)), coeff_mul]
  rw [Finset.sum_eq_single_of_mem (d, u * p) (Finset.mem_antidiagonal.mpr (Nat.add_comm ..))]
  · rw [coeff_expand_mul hp.pos, mul_comm]
  · rintro ⟨i, j⟩ hij hne
    have hij' := Finset.mem_antidiagonal.mp hij
    by_cases hi : 2 * d < i
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi), zero_mul]
    by_cases hj : p ∣ j
    · have he := congrArg (· % p) hij'
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hj, Nat.add_zero, Nat.mod_mod,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd] at he
      have hid : i = d := by
        by_cases hip : i < p
        · rwa [Nat.mod_eq_of_lt hip] at he
        · rw [Nat.mod_eq_sub_mod (by omega : p ≤ i), Nat.mod_eq_of_lt (by omega)] at he
          omega
      exact (hne (Prod.ext hid (by omega))).elim
    · rw [coeff_expand hp.pos, ite_eq_right hj, mul_zero]

/-- **Single-digit append law for Laurent constant coefficients.** For integer coefficients
$\alpha$, $\beta$, $\gamma$, let $P = \alpha x^{-1} + \beta + \gamma x$ and let $A_j$ be the
constant coefficient of $P^j$. For a prime $p$ and a base-$p$ digit $d < p$,
$A_{up+d} \equiv A_u A_d \pmod p$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 4 (pp. 8–9). -/
public theorem linearLaurent_append_digit (α β γ : ℤ) {p : ℕ} (hp : p.Prime)
    (u d : ℕ) (hd : d < p) :
    let f := linearLaurent α β γ
    (f ^ (u * p + d)).coeff 0 ≡ (f ^ u).coeff 0 * (f ^ d).coeff 0 [ZMOD p] := by
  dsimp only
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul]
  simp only [linearLaurent, cast_linearLaurentForm_pow_coeff_zero]
  exact middleCoeff_append_digit hp _ Polynomial.natDegree_quadratic_le u d hd

-- The digit-append law for the central trinomial sequence.
public theorem centralTrinomial_append_digit (a b : ℤ) {p : ℕ} (hp : p.Prime)
    (u d : ℕ) (hd : d < p) :
    centralTrinomial a b (u * p + d) ≡
      centralTrinomial a b u * centralTrinomial a b d [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul]
  simp only [centralTrinomial_cast_eq_coeff]
  exact middleCoeff_append_digit hp _ Polynomial.natDegree_quadratic_le u d hd

/-- **Digit-append law for a block.** Let `p > 0` and let `a` be an integer sequence with
`a 0 = 1`. If appending any single digit less than `p` multiplies the corresponding values
modulo `p`, the same law holds for a block of `k` digits represented by `v < p ^ k`. -/
public theorem digitAppend_mul_pow_add {a : ℕ → ℤ} {p : ℕ} (hp : 0 < p) (hzero : a 0 = 1)
    (digit : ∀ u d, d < p → a (u * p + d) ≡ a u * a d [ZMOD p])
    (k u v : ℕ) (hv : v < p ^ k) :
    a (u * p ^ k + v) ≡ a u * a v [ZMOD p] := by
  induction k generalizing v with
  | zero =>
    obtain rfl : v = 0 := by simpa using hv
    simp [hzero]
  | succ k ih =>
    have hdiv : v / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [pow_succ] using hv
    have hmod : v % p < p := Nat.mod_lt _ hp
    have hv' := Nat.div_add_mod' v p
    calc
      a (u * p ^ (k + 1) + v) = a ((u * p ^ k + v / p) * p + v % p) := by
        congr 1
        rw [pow_succ]
        nth_rw 1 [← hv']
        ring
      _ ≡ a (u * p ^ k + v / p) * a (v % p) [ZMOD p] := digit _ _ hmod
      _ ≡ a u * a (v / p) * a (v % p) [ZMOD p] := (ih _ hdiv).mul_right _
      _ ≡ a u * a v [ZMOD p] := by
        rw [mul_assoc]
        exact ((digit (v / p) (v % p) hmod).symm.mul_left _).trans (by rw [hv'])

/-- **Digit product of a block of maximal digits.** For a positive base `p`, an integer
sequence `a` normalized by `a 0 = 1` and obeying the single-digit append law modulo `p`
satisfies `a (p ^ k - 1) ≡ a (p - 1) ^ k` modulo `p`. -/
public theorem digitAppend_pow_sub_one {a : ℕ → ℤ} {p : ℕ} (hp : 0 < p) (hzero : a 0 = 1)
    (digit : ∀ u d, d < p → a (u * p + d) ≡ a u * a d [ZMOD p]) (k : ℕ) :
    a (p ^ k - 1) ≡ a (p - 1) ^ k [ZMOD p] := by
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    have hs := congrArg (· * p) (Nat.sub_add_cancel (Nat.one_le_pow k p hp))
    rw [Nat.add_mul, Nat.one_mul] at hs
    have heq : p ^ (k + 1) - 1 = (p ^ k - 1) * p + (p - 1) := by
      rw [pow_succ]
      omega
    rw [heq, pow_succ]
    exact (digit _ _ (Nat.sub_lt hp Nat.one_pos)).trans (ih.mul_right _)

/-- **Digit decomposition without a carry for shifted sums.** Let `a` be an integer sequence
with `a 0 = 1` whose values multiply modulo the prime `p` when a base-`p` digit is appended.
Form `n` by
appending `m < p`, a block of `k` digits `p - 1`, and a last digit `d` to `q`. If `d + h < p`,
then the sum with weights `c` over the shifts from `0` through `h` is congruent to the same sum
at `d` times the prefix factor. The factor is the value at `(n - d) / p`, or equivalently
`a q * a m * a (p - 1) ^ k` modulo `p`. -/
public theorem linearCombination_no_carry_of_append_digit {a : ℕ → ℤ}
    (c : ℕ → ℤ) (h p q m k n₀ n : ℕ) (hp : p.Prime) (hm : m < p) (hsmall : n₀ + h < p)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + n₀)
    (hzero : a 0 = 1)
    (digit : ∀ u d, d < p → a (u * p + d) ≡ a u * a d [ZMOD p]) :
    let b := fun r : ℕ => ∑ i ∈ Finset.range (h + 1), c i * a (r + i)
    (b n ≡ a q * a m * a (p - 1) ^ k * b n₀ [ZMOD p]) ∧
      (b n ≡ a ((n - n₀) / p) * b n₀ [ZMOD p]) := by
  intro b
  let highDigits := (q * p + m) * p ^ k + (p ^ k - 1)
  have hblock := digitAppend_mul_pow_add hp.pos hzero digit k (q * p + m) (p ^ k - 1)
    (Nat.sub_lt (pow_pos hp.pos _) Nat.one_pos)
  have hprefix : a highDigits ≡ a q * a m * a (p - 1) ^ k [ZMOD p] := by
    refine hblock.trans ?_
    exact ((digit q m hm).mul_right _).trans
      ((digitAppend_pow_sub_one hp.pos hzero digit k).mul_left _)
  have hshift : b n ≡ a (highDigits) * b n₀ [ZMOD p] := by
    dsimp only [b]
    rw [Finset.mul_sum]
    apply Int.ModEq.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n + i = highDigits * p + (n₀ + i) by rw [hn, Nat.add_assoc]]
    simpa only [mul_left_comm] using (digit (highDigits) (n₀ + i) (by omega)).mul_left (c i)
  refine ⟨hshift.trans (hprefix.mul_right _), ?_⟩
  simpa only [hn, Nat.add_sub_cancel, Nat.mul_div_cancel _ hp.pos, highDigits] using hshift

set_option linter.unusedVariables false in
/-- **Digit formula for shifted sums of constant terms, small last digit.** Let $\alpha$, $\beta$,
$\gamma$ be integers with $\alpha \ne 0$ or $\gamma \ne 0$, and let $a_r$ be the constant term of
$(\alpha x^{-1} + \beta + \gamma x)^r$. Let $c_0, c_1, c_2, \dots$ be integers, let $h$ be a natural
number, and put $b_r = \sum_{i=0}^{h} c_i a_{r+i}$. Let $p$ be a prime with $h < p$, and let $q$,
$m$, $k$, $n_0$ be natural numbers with $m < p$, $m \ne p - 1$, $n_0 < p$ and $n_0 < p - h$. If
$n = ((qp + m)p^k + p^k - 1)p + n_0$, that is, $n$ is obtained from $q$ by appending the base-$p$
digits $m$, then $k$ digits $p - 1$, then $n_0$, then
$$
b_n \equiv a_q \, a_m \, a_{p-1}^k \sum_{i=0}^{h} c_i a_{n_0+i} \pmod p
\quad \text{and} \quad
b_n \equiv a_{(n - n_0)/p} \, b_{n_0} \pmod p.
$$

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Lemma 1. -/
public theorem constantTermLinearCombination_small_last_digit
    (α β γ : ℤ) (hdegree : α ≠ 0 ∨ γ ≠ 0) (c : ℕ → ℤ)
    (h p q m k n₀ n : ℕ) (hp : p.Prime) (hph : h < p)
    (hm : m < p) (hn₀ : n₀ < p) (hmne : m ≠ p - 1)
    (hnsmall : n₀ < p - h)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + n₀) :
    let a := fun r : ℕ => (linearLaurent α β γ ^ r).coeff 0
    let b := fun r : ℕ => ∑ i ∈ Finset.range (h + 1), c i * a (r + i)
    (b n ≡ a q * a m * a (p - 1) ^ k *
        (∑ i ∈ Finset.range (h + 1), c i * a (n₀ + i)) [ZMOD p]) ∧
      (b n ≡ a ((n - n₀) / p) * b n₀ [ZMOD p]) := by
  exact linearCombination_no_carry_of_append_digit (a := fun r => (linearLaurent α β γ ^ r).coeff 0)
    c h p q m k n₀ n hp hm (by omega) hn
    (by rw [pow_zero, AddMonoidAlgebra.coeff_one_zero]) (linearLaurent_append_digit α β γ hp)

-- Repeatedly detach the least significant digit, starting from the empty product at zero.
private theorem digit_product_of_append_digit {p : ℕ} (hp : p.Prime) {a : ℕ → ℤ}
    (hzero : a 0 = 1) (digit : ∀ u d, d < p → a (u * p + d) ≡ a u * a d [ZMOD p]) (n : ℕ) :
    a n ≡ ((p.digits n).map a).prod [ZMOD p] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hzero]
    · rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.map_cons, List.prod_cons, mul_comm]
      have step := digit (n / p) (n % p) (Nat.mod_lt _ hp.pos)
      simpa only [Nat.div_add_mod'] using
        step.trans ((ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)).mul_right _)

/-- **Lucas property for constant terms of powers of linear Laurent polynomials.** Let $p$ be a
prime, let $\alpha$, $\beta$, $\gamma$, $a$, $b$ be integers, and let $n$ be a natural number whose
base-$p$ digits are $d_0, \dots, d_s$ (there are none when $n = 0$, and both products below are
then $1$). Write $\operatorname{ct}(F)$ for the constant term of a Laurent polynomial $F$ and put
$P = \alpha x^{-1} + \beta + \gamma x$. Then
$$
\operatorname{ct}(P^n) \equiv \prod_{i=0}^{s} \operatorname{ct}(P^{d_i}) \pmod p,
$$
and the generalized central trinomial coefficients $T_r = \operatorname{ct}((a x^{-1} + b + a x)^r)$
satisfy $T_n \equiv \prod_{i=0}^{s} T_{d_i} \pmod p$.

The source assumes that $P$ has degree one; here $\alpha$ and $\gamma$ are arbitrary, which
includes that case.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Proposition 4. -/
public theorem constantTerm_linearLaurent_pow_digits (α β γ a b : ℤ) (p n : ℕ)
    (hp : p.Prime) :
    (linearLaurent α β γ ^ n).coeff 0 ≡
        ((Nat.digits p n).map fun d => (linearLaurent α β γ ^ d).coeff 0).prod [ZMOD p] ∧
      centralTrinomial a b n ≡
        ((Nat.digits p n).map fun d => centralTrinomial a b d).prod [ZMOD p] := by
  exact ⟨digit_product_of_append_digit hp (a := fun i => (linearLaurent α β γ ^ i).coeff 0)
      (by rw [pow_zero, AddMonoidAlgebra.coeff_one_zero])
      (linearLaurent_append_digit α β γ hp) n,
    digit_product_of_append_digit hp (centralTrinomial_zero a b)
      (centralTrinomial_append_digit a b hp) n⟩

/-- **Nonvanishing of central trinomial coefficients from their base-$p$ digits.** Let $a,b$
be integers and let $p$ be prime. If $T^{(a,b)}_r$ is nonzero modulo $p$ for every $r < p$,
then $T^{(a,b)}_n$ is nonzero modulo $p$ for every natural number $n$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, p. 12 (observation following Corollary 3). -/
public theorem centralTrinomial_mod_prime_ne_zero
    (a b : ℤ) (p n : ℕ) (hp : p.Prime)
    (hT : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p])) :
    ¬(centralTrinomial a b n ≡ 0 [ZMOD p]) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (constantTerm_linearLaurent_pow_digits a b a a b p n hp).2
  rw [← ZMod.intCast_eq_intCast_iff] at h ⊢
  change _ = Int.castRingHom (ZMod p) (((p.digits n).map (centralTrinomial a b)).prod) at h
  rw [map_list_prod, List.map_map] at h
  rw [Int.cast_zero, h]
  refine List.prod_ne_zero fun hz => ?_
  obtain ⟨d, hd, htd⟩ := List.mem_map.mp hz
  apply hT d (Nat.digits_lt_base hp.one_lt hd)
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (htd.trans Int.cast_zero.symm)

section

open Polynomial

/-- Up to degree `2(p-1)`, precisely two power sums contribute to the sum of evaluations. -/
private theorem sum_eval_eq_neg_coeffs {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (hf : f.natDegree ≤ 2 * (p - 1)) :
    (∑ x : ZMod p, f.eval x) = -f.coeff (p - 1) - f.coeff (2 * (p - 1)) := by
  let m := p - 1
  have hm : 0 < m := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hsmall (i : ℕ) (hi : i < m) : (∑ x : ZMod p, x ^ i) = 0 :=
    FiniteField.sum_pow_lt_card_sub_one _ i (by rwa [ZMod.card])
  have hshift (i : ℕ) (hi : 0 < i) : (∑ x : ZMod p, x ^ (m + i)) = ∑ x : ZMod p, x ^ i := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = 0
    · simp [hx, hi.ne']
    · rw [pow_add, ZMod.pow_card_sub_one_eq_one hx, one_mul]
  have hmSum : (∑ x : ZMod p, x ^ m) = -1 := by
    calc
      (∑ x : ZMod p, x ^ m) = ∑ x : ZMod p, ((1 : ZMod p) - if x = 0 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = 0 <;> simp [m, ZMod.pow_card_sub_one, hx]
      _ = _ := by simp [Finset.sum_sub_distrib, ZMod.card]
  have hsum (i : ℕ) (hi : i ≤ 2 * m) :
      f.coeff i * (∑ x : ZMod p, x ^ i) =
        (if i = m then -f.coeff i else 0) + (if i = 2 * m then -f.coeff i else 0) := by
    by_cases h₁ : i = m
    · subst i
      simp [hmSum, show m ≠ 2 * m by omega]
    by_cases h₂ : i = 2 * m
    · subst i
      simp only [ite_eq_right h₁, ite_true, zero_add]
      rw [show 2 * m = m + m by omega, hshift m hm, hmSum, mul_neg_one]
    rw [ite_eq_right h₁, ite_eq_right h₂, add_zero]
    have hzero : (∑ x : ZMod p, x ^ i) = 0 := by
      by_cases h : i < m
      · exact hsmall i h
      calc
        _ = ∑ x : ZMod p, x ^ (i - m) := by
          simpa only [show m + (i - m) = i by omega] using hshift (i - m) (by omega)
        _ = 0 := hsmall (i - m) (by omega)
    rw [hzero, mul_zero]
  change _ = -f.coeff m - f.coeff (2 * m)
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => hsum i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))),
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [Finset.mem_range, show m < 2 * m + 1 by omega, sub_eq_add_neg]

/-- Fermat evaluation sums the indicator of the nonroots of the quadratic. -/
private theorem sum_quadratic_pow {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (∑ x : ZMod p, (a * (x * x) + b * x + a) ^ (p - 1)) =
      -(∑ x : ZMod p, if a * (x * x) + b * x + a = 0 then 1 else 0) := by
  simp_rw [ZMod.pow_card_sub_one]
  have h (x : ZMod p) : (if a * (x * x) + b * x + a ≠ 0 then 1 else 0) =
      (1 : ZMod p) - (if a * (x * x) + b * x + a = 0 then 1 else 0) := by
    by_cases hx : a * (x * x) + b * x + a = 0 <;> simp [hx]
  simp_rw [h, Finset.sum_sub_distrib]
  simp [ZMod.card]

/-- **Squared central trinomial coefficient at one less than a prime.** Let $a, b$ be integers,
let $T_n$ be the constant term of $(a x^{-1} + b + a x)^n$, and let $p$ be a prime with
$b^2 - 4a^2 \not\equiv 0 \pmod p$. Then $T_{p-1}^2 \equiv 1 \pmod p$.

This is the source's Corollary 2 in an equivalent squared form, which avoids an inverse residue
modulo $p$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Corollary 2. -/
public theorem centralTrinomial_prime_minus_one_sq
    (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (hdisc : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p])) :
    centralTrinomial a b (p - 1) ^ 2 ≡ 1 [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b
  let Q : (ZMod p)[X] := Polynomial.C A * X ^ 2 + Polynomial.C B * X + Polynomial.C A
  have hd : discrim A B A ≠ 0 := by
    rw [← ZMod.intCast_eq_intCast_iff] at hdisc
    push_cast at hdisc
    simpa only [discrim, pow_two, mul_assoc, A, B] using hdisc
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, centralTrinomial_cast_eq_coeff]
  change ((Q ^ (p - 1)).coeff (p - 1)) ^ 2 = 1
  rcases hp.two_le.eq_or_lt with rfl | hp2
  · have h4 : (4 : ZMod 2) = 0 := by
      exact (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide)
    have hB : B ≠ 0 := by
      intro hB
      exact hd (by simp [discrim, hB, h4])
    have hcoeff : Q.coeff 1 = B := by
      simp [Q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    change ((Q ^ 1).coeff 1) ^ 2 = 1
    rw [pow_one, hcoeff, show B = 1 by simpa using ZMod.pow_card_sub_one_eq_one hB, one_pow]
  by_cases hA : A = 0
  · have hB : B ≠ 0 := by
      intro hB
      exact hd (by simp [discrim, hA, hB])
    have hQ : Q = Polynomial.C B * X := by simp [Q, hA]
    rw [hQ, mul_pow, ← (Polynomial.C (R := ZMod p)).map_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one, ZMod.pow_card_sub_one_eq_one hB, one_pow]
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  let : NeZero (2 : ZMod p) := ⟨htwo⟩
  have hQdeg : Q.natDegree ≤ 2 := Polynomial.natDegree_quadratic_le
  have htop : (Q ^ (p - 1)).coeff (2 * (p - 1)) = 1 := by
    rw [Nat.mul_comm 2, Polynomial.coeff_pow_of_natDegree_le hQdeg]
    have h : Q.coeff 2 = A := by
      simp [Q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [h, ZMod.pow_card_sub_one_eq_one hA]
  have hEval := sum_eval_eq_neg_coeffs (Q ^ (p - 1))
    (by simpa only [Nat.mul_comm 2] using Polynomial.natDegree_pow_le_of_le (p - 1) hQdeg)
  have hEvalQ (x : ZMod p) : Q.eval x = A * (x * x) + B * x + A := by simp [Q, pow_two]
  simp_rw [Polynomial.eval_pow, hEvalQ, htop] at hEval
  rw [sum_quadratic_pow] at hEval
  -- A nonzero discriminant gives either two distinct roots or none.
  by_cases hs : ∃ s : ZMod p, discrim A B A = s * s
  · obtain ⟨s, hs⟩ := hs
    let u := (-B + s) / (2 * A)
    let v := (-B - s) / (2 * A)
    have hs0 : s ≠ 0 := by
      intro h
      exact hd (by simp [hs, h])
    have huv : u ≠ v := by
      intro h
      have h' := (div_left_inj₀ (mul_ne_zero htwo hA)).mp h
      apply mul_ne_zero htwo hs0
      linear_combination h'
    have hind (x : ZMod p) :
        (if A * (x * x) + B * x + A = 0 then 1 else 0 : ZMod p) =
          (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
      have hroot : A * (x * x) + B * x + A = 0 ↔ x = u ∨ x = v :=
        quadratic_eq_zero_iff hA hs x
      by_cases hu : x = u
      · have hv : x ≠ v := hu ▸ huv
        rw [ite_eq_left (hroot.mpr (Or.inl hu)), ite_eq_left hu, ite_eq_right hv, add_zero]
      · by_cases hv : x = v
        · rw [ite_eq_left (hroot.mpr (Or.inr hv)), ite_eq_right hu, ite_eq_left hv, zero_add]
        · rw [ite_eq_right (fun h => (hroot.mp h).elim hu hv),
            ite_eq_right hu, ite_eq_right hv, zero_add]
    simp_rw [hind, Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hEval
    have h : (Q ^ (p - 1)).coeff (p - 1) = 1 := by linear_combination hEval
    rw [h, one_pow]
  · have hroot (x : ZMod p) : A * (x * x) + B * x + A ≠ 0 := by
      intro h
      apply hs
      exact ⟨2 * A * x + B, by simpa only [pow_two] using discrim_eq_sq_of_quadratic_eq_zero h⟩
    simp only [ite_eq_right (hroot _), Finset.sum_const_zero, neg_zero] at hEval
    have h : (Q ^ (p - 1)).coeff (p - 1) = -1 := by linear_combination hEval
    rw [h, neg_sq, one_pow]

-- Characteristic `p` gives a repeating `1, -1, 0` coefficient pattern below degree `p`.
-- At degree `p`, the `p`th power itself has coefficient one.
private theorem centralTrinomial_one_one_prime_coeffs (p : ℕ) [Fact p.Prime] :
    (centralTrinomial 1 1 p : ZMod p) = 1 ∧
      (centralTrinomial 1 1 (p - 1) : ZMod p) =
        if (p - 1) % 3 = 0 then 1 else if (p - 1) % 3 = 1 then -1 else 0 := by
  have hp : p.Prime := Fact.out
  let Q : (ZMod p)[X] := X ^ 2 + X + 1
  have hchar : Q ^ p = X ^ (2 * p) + X ^ p + 1 := by
    simp only [Q, add_pow_char, ← pow_mul, one_pow]
  have hfactor : ((1 : (ZMod p)[X]) - X) * Q = 1 - X ^ 3 := by
    dsimp only [Q]
    ring
  have hprod : ((1 : (ZMod p)[X]) - X ^ 3) * Q ^ (p - 1) =
      (1 - X) + X ^ p * (1 - X) + X ^ (2 * p) * (1 - X) := by
    have hpow := pow_succ' Q (p - 1)
    rw [Nat.sub_add_cancel hp.one_le] at hpow
    calc
      _ = (1 - X) * Q ^ p := by rw [← hfactor, hpow]; ring
      _ = _ := by rw [hchar]; ring
  let F := Q ^ (p - 1)
  have hcoeff (k : ℕ) (hk : k < p) : F.coeff k -
      (if 3 ≤ k then F.coeff (k - 3) else 0) =
        (if k = 0 then 1 else 0) - (if 1 = k then 1 else 0) := by
    have h := congrArg (fun f : (ZMod p)[X] => f.coeff k) hprod
    change ((1 - X ^ 3) * F).coeff k = _ at h
    rw [sub_mul, one_mul] at h
    have hk₂ : ¬ 2 * p ≤ k := by omega
    simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X, ite_eq_right (not_le.mpr hk), ite_eq_right hk₂,
      add_zero] using h
  have hpattern (k : ℕ) (hk : k < p) : F.coeff k =
      if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have h := hcoeff k hk
      by_cases h₃ : 3 ≤ k
      · rw [ite_eq_left h₃, ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : 1 ≠ k),
          sub_self, sub_eq_zero] at h
        rw [h, ih (k - 3) (by omega) (by omega)]
        have hm : (k - 3) % 3 = k % 3 := by omega
        rw [hm]
      · interval_cases k <;> norm_num at h ⊢ <;> exact h
  constructor
  · rw [centralTrinomial_cast_eq_coeff]
    simpa only [Int.cast_one, map_one, one_mul] using (show (Q ^ p).coeff p = 1 by
      have hp₀ := hp.pos
      rw [hchar]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, show p ≠ 2 * p by omega, hp.ne_zero])
  · rw [centralTrinomial_cast_eq_coeff]
    simpa only [Int.cast_one, map_one, one_mul] using
      hpattern (p - 1) (Nat.sub_lt hp.pos (by decide))

/-- **Primes dividing the Motzkin number $M_{p-2}$.** A prime $p$ divides the Motzkin number
$M_{p-2} = M^{(1,1)}_{p-2}$ if and only if $p \equiv 1 \pmod 3$.

For $p = 2$ both sides are false, since $M_0 = 1$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Proposition 3. -/
public theorem prime_dvd_motzkin_prime_minus_two_iff
    (p : ℕ) (hp : p.Prime) :
    generalizedMotzkin 1 1 (p - 2) ≡ 0 [ZMOD p] ↔ p ≡ 1 [MOD 3] := by
  rcases hp.two_le.eq_or_lt with rfl | hp₂
  · have h := congrArg (fun L : List ℤ => L[0]?) generalizedMotzkin_one_one_values
    have h0 : generalizedMotzkin 1 1 0 = 1 := by simpa using h
    rw [show 2 - 2 = 0 by decide, h0]
    decide
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpcoeff, hprev⟩ := centralTrinomial_one_one_prime_coeffs p
  have h₂ : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have idx₂ : p - 2 + 2 = p := Nat.sub_add_cancel hp.two_le
  have idx₁ : p - 2 + 1 = p - 1 := by omega
  have idx₀ : ((p - 2 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub hp.two_le, ZMod.natCast_self, zero_sub]
    norm_num
  have hrec := congrArg (Int.castRingHom (ZMod p)) (centralTrinomial_recurrence 1 1 (p - 2))
  have hmot := congrArg (Int.castRingHom (ZMod p))
    (generalizedMotzkin_centralTrinomial_relation 1 1 (p - 2))
  push_cast at hrec hmot
  norm_num [idx₂, idx₁, idx₀] at hrec hmot
  have he : (2 : ZMod p) * (generalizedMotzkin 1 1 (p - 2) : ZMod p) =
      (centralTrinomial 1 1 (p - 1) : ZMod p) - 1 := by
    rw [← hpcoeff]
    linear_combination hmot + hrec
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  have hzero : (generalizedMotzkin 1 1 (p - 2) : ZMod p) = 0 ↔
      (centralTrinomial 1 1 (p - 1) : ZMod p) = 1 := by
    rw [← mul_eq_zero_iff_left h₂, he, sub_eq_zero]
  rw [hzero, hprev]
  have hneg : (-1 : ZMod p) ≠ 1 := fun h => h₂ (by linear_combination -h)
  have hmod : p ≡ 1 [MOD 3] ↔ (p - 1) % 3 = 0 := by
    change p % 3 = 1 ↔ (p - 1) % 3 = 0
    omega
  rw [hmod]
  by_cases hk : (p - 1) % 3 = 0
  · simp [hk]
  · by_cases hl : (p - 1) % 3 = 1 <;> simp [hk, hl, hneg, zero_ne_one]

end

/-- **Zeros of generalized Motzkin numbers with a small last digit.** Let $a, b$ be integers and
let $p > 2$ be a prime with $b^2 - 4a^2 \not\equiv 0 \pmod p$, and suppose that the generalized
central trinomial coefficients satisfy $T^{(a,b)}_r \not\equiv 0 \pmod p$ for every $r < p$. Let
$q, n_0$ be natural numbers with $n_0 < p - 2$ and let $n = qp + n_0$. Then $p$ divides the
generalized Motzkin number $M^{(a,b)}_n$ if and only if $p$ divides $M^{(a,b)}_{n_0}$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Corollary 3. -/
public theorem generalizedMotzkin_zero_digit_below_prime_minus_two
    (a b : ℤ) (p q n₀ n : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hdisc : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p]))
    (hT : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p]))
    (hn₀ : n₀ < p - 2) (hn : n = q * p + n₀) :
    generalizedMotzkin a b n ≡ 0 [ZMOD p] ↔
      generalizedMotzkin a b n₀ ≡ 0 [ZMOD p] := by
  subst n
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b
  simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  by_cases ha : A = 0
  · have hdisc' : B ^ 2 - 4 * A ^ 2 ≠ 0 := by
      simpa only [A, B, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_sub,
        Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hdisc
    have hb : B ≠ 0 := fun h => hdisc' (by simp [ha, h])
    rw [cast_motzkin_of_cast_a_eq_zero a b p _ ha, cast_motzkin_of_cast_a_eq_zero a b p _ ha]
    exact iff_of_false (pow_ne_zero _ hb) (pow_ne_zero _ hb)
  · let t (r : ℕ) : ZMod p := centralTrinomial a b r
    have hq : t q ≠ 0 := by
      simpa only [t, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using
        centralTrinomial_mod_prime_ne_zero a b p q hp hT
    -- The zero, one, and two shifts all stay within the last digit.
    have hsplit (d : ℕ) (hd : d < p) : t (q * p + d) = t q * t d := by
      have h := centralTrinomial_append_digit a b hp q d hd
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul] at h
      exact h
    have hshift (i : ℕ) (hi : i ≤ 2) : t (q * p + n₀ + i) = t q * t (n₀ + i) := by
      rw [Nat.add_assoc]
      exact hsplit _ (by omega)
    have hrel (r : ℕ) : 2 * A ^ 2 * (generalizedMotzkin a b r : ZMod p) =
        (4 * A ^ 2 - B ^ 2) * t r + 2 * B * t (r + 1) - t (r + 2) := by
      have h := congrArg (Int.castRingHom (ZMod p))
        (generalizedMotzkin_centralTrinomial_relation a b r)
      simp only [map_mul, map_sub, map_add, map_pow, map_ofNat] at h
      simpa only [A, B, t, Int.coe_castRingHom] using h
    have hfac : 2 * A ^ 2 * (generalizedMotzkin a b (q * p + n₀) : ZMod p) =
        t q * (2 * A ^ 2 * (generalizedMotzkin a b n₀ : ZMod p)) := by
      rw [hrel, hrel n₀, hsplit n₀ (by omega), hshift 1 (by decide), hshift 2 (by decide)]
      ring
    have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    have hscale : 2 * A ^ 2 ≠ 0 := mul_ne_zero htwo (pow_ne_zero _ ha)
    rw [← mul_eq_zero_iff_left hscale, hfac, mul_eq_zero_iff_left hq, mul_eq_zero_iff_left hscale]

end MetaMathlibExt
