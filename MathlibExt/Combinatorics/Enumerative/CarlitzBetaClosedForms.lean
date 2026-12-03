/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomials
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import MathlibExt.Combinatorics.Enumerative.BinomialInversion
import MathlibExt.Combinatorics.Enumerative.QFallingFactorialSums

/-!
# Closed forms for extended Carlitz q-Bernoulli polynomials

The extended Carlitz polynomials admit an alternating coefficient formula and a binomial expansion
in their values at zero. These values satisfy a recurrence from degree two onwards.
For real $q > 0$ with $q \ne 1$, the expansion of powers of the $q$-bracket in the $q$-falling
factorial basis also gives a $q$-Stirling formula for $\beta_n + q\beta_{n+1}$: differentiate
Farhi's weighted sums of falling factorials as polynomials in $q^x$ and evaluate at $q^x=1$.
For these same bases, the binomial expansion in the values at zero also characterizes
Carlitz-type sequences of real-valued functions on $\mathbb{R}$: binomial inversion recovers the
associated coefficients from those values.

## References

* Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
  Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, pp. 1–29,
  Theorem 2.1 (pp. 5–8), Lemma 2.2 (p. 6), Proposition 2.9, Proposition 2.14, and
  Corollary 2.18 (pp. 27–28).
  https://math.colgate.edu/~integers/aa85/aa85.pdf
* For the converse of Theorem 2.1 we use `MetaMathlibExt.binomial_inversion_iff` from
  `MathlibExt.Combinatorics.Enumerative.BinomialInversion`. Farhi cites L. Comtet,
  *Advanced Combinatorics. The Art of Finite and Infinite Expansions*, revised and enlarged ed.,
  D. Reidel, 1974, and J. Riordan, *Combinatorial Identities*, Wiley, 1968, for binomial inversion.
-/

namespace MetaMathlibExt

open Finset

namespace extendedCarlitzBetaPoly_closed_forms

private theorem smul_add_smul_one_pow_apply
    (A : Module.End ℝ (ℕ → ℝ)) (u v : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    ((u • A + v • 1) ^ n) a 0 =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (A ^ k) a 0 * u ^ k * v ^ (n - k) := by
  have hcomm : Commute (u • A) (v • (1 : Module.End ℝ (ℕ → ℝ))) := by
    change (u • A) * (v • 1) = (v • 1) * (u • A)
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul, mul_comm u v]
  rw [hcomm.add_pow, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [smul_pow, one_pow, smul_mul_assoc, mul_smul_comm, mul_one, mul_apply_eq_comp,
    natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Binomial expansion of a Carlitz-type sequence.** For $q>0$, a Carlitz-type sequence with
associated coefficients $(a_k)$ satisfies
$T_n(x) = \sum_{k=0}^{n} \binom{n}{k} T_k(0) q^{kx} [x]_q^{n-k}$ for all natural $n$ and real $x$.
Here $[x]_q$ is taken to be zero when $q=1$.

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Theorem 2.1,
pp. 5–8 (forward implication for $q \ne 1$). -/
public theorem _root_.MetaMathlibExt.IsCarlitzTypeWith.sum_choose_eval_zero {q : ℝ} (hq0 : 0 < q)
    {T : ℕ → ℝ → ℝ} {a : ℕ → ℝ} (hT : IsCarlitzTypeWith q T a) (n : ℕ) (x : ℝ) :
    T n x = ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * T k 0 * q ^ ((k : ℝ) * x) * qBracket q x ^ (n - k) := by
  let S : Module.End ℝ (ℕ → ℝ) := LinearMap.funLeft ℝ ℝ Nat.succ
  have hS (k i : ℕ) : (S ^ k) a i = a (i + k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (S ^ k) a (i + 1) = a (i + (k + 1))
      rw [ih, Nat.add_right_comm]
      rfl
  let c : ℝ := (q - 1)⁻¹
  let D (u : ℝ) : Module.End ℝ (ℕ → ℝ) := (c * u) • S + (-c) • 1
  have hrpow (y : ℝ) (k : ℕ) : (q ^ y) ^ k = q ^ ((k : ℝ) * y) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm y]
  -- The normalized weighted forward difference realizes the alternating sum.
  have hD (n : ℕ) (y : ℝ) : (D (q ^ y) ^ n) a 0 = T n y := by
    simp only [D]
    rw [smul_add_smul_one_pow_apply, hT n y, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hc : c ^ k * c ^ (n - k) = ((q - 1) ^ n)⁻¹ := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk)), inv_pow]
    rw [hS, zero_add, mul_pow, hrpow, show -c = (-1 : ℝ) * c by ring, mul_pow, ← hc]
    ring
  have htranslate : D (q ^ x) = q ^ x • D 1 + qBracket q x • 1 := by
    simp only [D, mul_one, smul_add, smul_smul, add_assoc, ← add_smul]
    have hscalar : q ^ x * -c + qBracket q x = -c := by
      rw [qBracket, div_eq_mul_inv]
      change q ^ x * -c + (q ^ x - 1) * c = -c
      ring
    rw [hscalar, mul_comm c]
  have hzero (k : ℕ) : (D 1 ^ k) a 0 = T k 0 := by
    simpa only [Real.rpow_zero] using hD k 0
  rw [← hD n x, htranslate, smul_add_smul_one_pow_apply]
  simp only [hzero, hrpow]

end extendedCarlitzBetaPoly_closed_forms

/-- **Characterization of Carlitz-type sequences.** Let $q > 0$ with $q \ne 1$ be real and write
$[x] = (q^x - 1)/(q - 1)$. A sequence of functions $T_n : \mathbb{R} \to \mathbb{R}$ is
Carlitz-type with some associated real sequence $(a_k)$ if and only if for every natural $n$ and
every real $x$, $T_n(x) = \sum_{k=0}^{n} \binom{n}{k} T_k(0) q^{kx} [x]^{n-k}$.

This is a $q$-analogue of the characterization of Appell sequences.

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Theorem 2.1
(`integers-2026-A85-thm-2-1`). -/
public theorem isCarlitzType_iff_sum_choose (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (T : ℕ → ℝ → ℝ) :
    (∃ a, IsCarlitzTypeWith q T a) ↔
      ∀ n x, T n x = ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * T k 0 * q ^ ((k : ℝ) * x) * qBracket q x ^ (n - k) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ha.sum_choose_eval_zero hq0
  · intro hT
    let v (k : ℕ) : ℝ := (q - 1) ^ k * T k 0
    let a (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), (n.choose k : ℝ) * v k
    have hv := (binomial_inversion_iff a v).mp (fun _ => rfl)
    let U (n : ℕ) (x : ℝ) : ℝ := ((q - 1) ^ n)⁻¹ *
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k * q ^ ((k : ℝ) * x)
    have hU : IsCarlitzTypeWith q U a := fun _ _ => rfl
    have hzero (n : ℕ) : U n 0 = T n 0 := by
      calc
        U n 0 = ((q - 1) ^ n)⁻¹ * v n := by
          simp only [U, mul_zero, Real.rpow_zero, mul_one, ← hv n]
        _ = T n 0 := by
          rw [show v n = (q - 1) ^ n * T n 0 from rfl, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hq1)), one_mul]
    have hEq : U = T := by
      funext n x
      rw [hU.sum_choose_eval_zero hq0 n x, hT n x]
      exact sum_congr rfl fun k _ => by rw [hzero k]
    exact ⟨a, hEq ▸ hU⟩

/-- **Closed forms for the extended Carlitz $q$-Bernoulli polynomials.** Let $q > 0$ with
$q \ne 1$ be real, write $[x] = (q^x - 1)/(q - 1)$, let $r$ be a natural number, and let
$\beta_n^{(r)}(x)$ be the extended Carlitz $q$-Bernoulli polynomials. Put $a_k = (k + r)/[k + r]$
for natural $k$ with $k + r \ne 0$, and $a_0 = 1$ if $r = 0$. Then:
(i) for every natural $n$ and real $x$,
$\beta_n^{(r)}(x) = (q - 1)^{-n} \sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} a_k q^{kx}$;
(ii) for every natural $n$ and real $x$,
$\beta_n^{(r)}(x) = \sum_{k=0}^{n} \binom{n}{k} \beta_k^{(r)}(0) q^{kx} [x]^{n-k}$;
(iii) for every natural $n \ge 2$,
$q^r \sum_{j=0}^{n} \binom{n}{j} q^j \beta_j^{(r)}(0) = \beta_n^{(r)}(0)$.

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Proposition 2.9
(`integers-2026-A85-prop-2-9`). -/
public theorem extendedCarlitzBetaPoly_closed_forms (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (r : ℕ) :
    (∀ n x, extendedCarlitzBetaPoly q r n x = ((q - 1) ^ n)⁻¹ *
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
          (if k + r = 0 then 1 else ((k + r : ℕ) : ℝ) / qBracket q ((k + r : ℕ) : ℝ)) *
            q ^ ((k : ℝ) * x)) ∧
      (∀ n x, extendedCarlitzBetaPoly q r n x = ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * extendedCarlitzBetaPoly q r k 0 * q ^ ((k : ℝ) * x) *
          qBracket q x ^ (n - k)) ∧
      ∀ n, 2 ≤ n → q ^ r * ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * q ^ j * extendedCarlitzBetaPoly q r j 0 =
          extendedCarlitzBetaPoly q r n 0 := by
  have hcoeff (r : ℕ) : IsCarlitzTypeWith q (extendedCarlitzBetaPoly q r) fun k =>
      if k + r = 0 then 1 else ((k + r : ℕ) : ℝ) / qBracket q ((k + r : ℕ) : ℝ) := by
    induction r with
    | zero =>
      intro n x
      simp only [extendedCarlitzBetaPoly_zero, carlitzEtaPoly, Nat.add_zero]
    | succ r ih =>
      have hshift := (isCarlitzTypeWith_closure q hq0 hq1 _ _ ih).2.2.1
      intro n x
      rw [extendedCarlitzBetaPoly_succ]
      simpa only [Nat.add_assoc, Nat.add_comm 1 r] using hshift n x
  have hexpand := (hcoeff r).sum_choose_eval_zero hq0
  refine ⟨hcoeff r, hexpand, fun n hn => ?_⟩
  -- With a single summand at zero, the weighted power sum vanishes in degrees at least two.
  have hdiff := sum_qpow_mul_qBracket_pow_eq_extendedCarlitzBeta q hq0 hq1 r n 1
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  simp only [sum_range_one, Nat.cast_zero, qBracket_zero, zero_pow hn0, zero_pow hn1,
    mul_zero, zero_add, mul_one, Nat.cast_one, eq_comm (a := (0 : ℝ)), sub_eq_zero] at hdiff
  rw [hexpand n 1, qBracket_one hq1] at hdiff
  simpa only [one_pow, mul_one, Real.rpow_natCast, mul_right_comm] using hdiff

section QStirling

open Finset Polynomial

private noncomputable def qAntiderivative (q : ℝ) (r : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.lsum fun j => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
    ((q ^ (j + r) - 1)⁻¹ • (X ^ (j + r) - 1))

private lemma qAntiderivative_monomial (q : ℝ) (r j : ℕ) (c : ℝ) :
    qAntiderivative q r (monomial j c) = (c / (q ^ (j + r) - 1)) • (X ^ (j + r) - 1) := by
  simp [qAntiderivative, smul_smul, div_eq_mul_inv]

private lemma eval_qAntiderivative {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 0 < r)
    (P : ℝ[X]) (N : ℕ) :
    (qAntiderivative q r P).eval (q ^ N) = ∑ i ∈ range N, q ^ (i * r) * P.eval (q ^ i) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, eval_add, hP, hQ, mul_add, sum_add_distrib]
  | monomial j c =>
    have hz : q ^ (j + r) ≠ 1 := fun h =>
      hq1 ((pow_eq_one_iff_of_nonneg hq0.le (by omega)).mp h)
    simp only [qAntiderivative_monomial, eval_smul, eval_sub, eval_pow, eval_X, eval_one,
      smul_eq_mul, eval_monomial]
    have hsum : (∑ i ∈ range N, q ^ (i * r) * (c * (q ^ i) ^ j)) =
        c * ∑ i ∈ range N, (q ^ (j + r)) ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_mul, pow_add, mul_pow]
      ring
    rw [hsum, geom_sum_eq hz, ← pow_mul, ← pow_mul, Nat.mul_comm N (j + r)]
    ring

private lemma eq_of_eval_qpow_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {P Q : ℝ[X]}
    (h : ∀ N : ℕ, P.eval (q ^ N) = Q.eval (q ^ N)) : P = Q :=
  eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective (pow_right_injective₀ hq0 hq1)).mono
    (by rintro _ ⟨n, rfl⟩; exact h n))

private noncomputable def qMoment (q : ℝ) (r : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (q - 1) • (Polynomial.leval 1 ∘ₗ Polynomial.derivative ∘ₗ qAntiderivative q r)

private lemma qMoment_monomial {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (r j : ℕ) (c : ℝ) :
    qMoment q r (monomial j c) = c * (((j + r : ℕ) : ℝ) / qBracket q ((j + r : ℕ) : ℝ)) := by
  have hb := qBracket_sub hq0 hq1 (((j + r : ℕ) : ℝ)) 0
  simp only [sub_zero, Real.rpow_zero, one_mul, Real.rpow_natCast] at hb
  simp only [qMoment, LinearMap.smul_apply, LinearMap.comp_apply, Polynomial.leval_apply,
    qAntiderivative_monomial, derivative_smul, derivative_sub, derivative_X_pow, derivative_one,
    sub_zero, eval_smul, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, smul_eq_mul, hb]
  rw [div_div_eq_mul_div]
  ring

-- `X` is the variable `q^x`; the linear factor representing `[x-j]` vanishes at `q^j`.
private noncomputable def qLinearFactor (q : ℝ) (j : ℕ) : ℝ[X] :=
  (q ^ j * (q - 1))⁻¹ • (X - C (q ^ j))

private lemma eval_qLinearFactor {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (N j : ℕ) :
    (qLinearFactor q j).eval (q ^ N) = qBracket q ((N : ℝ) - j) := by
  rw [qBracket_sub hq0 hq1, Real.rpow_natCast, Real.rpow_natCast]
  simp [qLinearFactor, div_eq_inv_mul]

private noncomputable def qFallingPoly (q : ℝ) (k : ℕ) : ℝ[X] :=
  ∏ j ∈ range k, qLinearFactor q j

private lemma eval_qFallingPoly {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (N k : ℕ) :
    (qFallingPoly q k).eval (q ^ N) = ∏ j ∈ range k, qBracket q ((N : ℝ) - j) := by
  simp [qFallingPoly, eval_prod, eval_qLinearFactor hq0 hq1]

-- For Proposition 2.14, lift the coefficient of the falling factorial on its right to a
-- polynomial in `q^N`, equipped with the original normalization `q^(k*(k-1)/2)`.
private noncomputable def qFallingSumFactor (q : ℝ) (r k : ℕ) : ℝ[X] :=
  q ^ (k * (k - 1) / 2 + k) • ∑ l ∈ range r,
    (q ^ (l * k) * (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
       ∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) • X ^ (r - l - 1)

private lemma eval_qFallingSumFactor (q : ℝ) (r k N : ℕ) :
    (qFallingSumFactor q r k).eval (q ^ N) =
      q ^ (k * (k - 1) / 2) * (∑ l ∈ range r,
        q ^ ((r - l - 1) * N + (l + 1) * k) *
          (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
            ∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) := by
  simp only [qFallingSumFactor, eval_smul, eval_finsetSum, eval_pow, eval_X, smul_eq_mul,
    ← pow_mul, pow_add, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Nat.mul_comm N (r - l - 1), Nat.add_mul, one_mul, pow_add]
  ring

private lemma qAntiderivative_qFallingPoly {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {r : ℕ}
    (hr : 0 < r) (k : ℕ) :
    qAntiderivative q r (q ^ (k * (k - 1) / 2) • qFallingPoly q k) =
      qFallingSumFactor q r k * qFallingPoly q (k + 1) := by
  apply eq_of_eval_qpow_eq hq0 hq1
  intro N
  rw [eval_qAntiderivative hq0 hq1 hr, eval_mul, eval_qFallingSumFactor, eval_qFallingPoly hq0 hq1]
  simp only [eval_smul, smul_eq_mul, eval_qFallingPoly hq0 hq1, ← mul_left_comm (q ^ (_ / 2)),
    ← mul_sum, sum_qpow_mul_qFalling q hq0 hq1 r k N hr, mul_assoc]

private lemma eval_one_qLinearFactor_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (j : ℕ) :
    (qLinearFactor q (j + 1)).eval 1 = (-1 / q ^ (j + 1)) * qBracket q ((j : ℝ) + 1) := by
  have hb := qBracket_sub hq0 hq1 ((j : ℝ) + 1) 0
  simp only [sub_zero, Real.rpow_zero, one_mul, ← Nat.cast_succ, Real.rpow_natCast] at hb
  rw [← Nat.cast_succ, hb, Nat.succ_eq_add_one]
  simp only [qLinearFactor, eval_smul, eval_sub, eval_X, eval_C, smul_eq_mul, mul_inv_rev]
  ring

-- `[0]` is the only factor differentiated: all other terms still have the vanishing
-- factor `X - 1` after we evaluate at `X = 1`.
private lemma qMoment_qFallingPoly {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {r : ℕ}
    (hr : 0 < r) (k : ℕ) :
    qMoment q r (q ^ (k * (k - 1) / 2) • qFallingPoly q k) =
      ((-1 : ℝ) ^ k * ∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
        ∑ l ∈ range r, q ^ (l * k) * (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
          ∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j) := by
  have heval : (qLinearFactor q 0).eval 1 = 0 := by simp [qLinearFactor]
  have hderiv : (derivative (qLinearFactor q 0)).eval 1 = (q - 1)⁻¹ := by
    simp [qLinearFactor]
  have hprod : (∏ j ∈ range k, (qLinearFactor q (j + 1)).eval 1) =
      ((-1 : ℝ) ^ k * ∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) /
        q ^ (k * (k - 1) / 2 + k) := by
    have hExp : ∑ j ∈ range k, (j + 1) = k * (k - 1) / 2 + k := by
      simp [sum_add_distrib, sum_range_id]
    simp only [eval_one_qLinearFactor_succ hq0 hq1, prod_mul_distrib, prod_div_distrib,
      prod_const, card_range, prod_pow_eq_pow_sum, hExp, div_mul_eq_mul_div]
  simp only [qMoment, LinearMap.smul_apply, LinearMap.comp_apply, Polynomial.leval_apply,
    smul_eq_mul, qAntiderivative_qFallingPoly hq0 hq1 hr]
  rw [show qFallingPoly q (k + 1) = _ from prod_range_succ' (qLinearFactor q) k]
  simp only [derivative_mul, eval_add, eval_mul, heval, hderiv, mul_zero,
    eval_prod, hprod, qFallingSumFactor, eval_smul, eval_finsetSum, eval_pow, eval_X,
    one_pow, smul_eq_mul, mul_one]
  field_simp [sub_ne_zero.mpr hq1, hq0.ne']
  ring

private lemma qMoment_qLinearFactor_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {r : ℕ} (hr : 0 < r) (n : ℕ) :
    qMoment q r (qLinearFactor q 0 ^ n) = extendedCarlitzBetaPoly q r n 0 := by
  rw [(extendedCarlitzBetaPoly_closed_forms q hq0 hq1 r).1 n 0]
  simp only [qLinearFactor, pow_zero, one_mul, C_1, smul_pow, inv_pow,
    sub_eq_add_neg (X : ℝ[X]) 1, add_pow, map_smul, map_sum, smul_eq_mul, mul_zero,
    Real.rpow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hjr : j + r ≠ 0 := by omega
  have hmon : (X : ℝ[X]) ^ j * (-1) ^ (n - j) * (n.choose j : ℝ[X]) =
      monomial j ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ)) := by
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hmon, qMoment_monomial hq0 hq1, ite_eq_right hjr]

/-- **Carlitz $q$-Bernoulli numbers via $q$-Stirling numbers.** Let $q > 0$ with $q \ne 1$, write
$[x] = (q^x - 1)/(q - 1)$, $[x]_k = [x][x - 1] \cdots [x - k + 1]$ and $[k]! = [1][2] \cdots [k]$
(empty products are $1$), and let $\beta_n = \beta_n(0)$ be Carlitz's $q$-Bernoulli numbers. If
real numbers $S_q(m,k)$ satisfy $[x]^m = \sum_{k=0}^{m} q^{k(k-1)/2} S_q(m,k) [x]_k$ for every
natural number $m$ and every real $x$ (this is the defining identity of Carlitz's $q$-Stirling
numbers of the second kind), then for every natural number $n$,
$\beta_n + q \beta_{n+1} = \sum_{k=0}^{n} (-1)^k \frac{[k]!}{[k+2]} S_q(n,k)$.

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Corollary 2.18
(`integers-2026-A85-cor-2-18`). -/
public theorem carlitzBeta_add_mul_succ_eq_sum_qStirling (q : ℝ) (hq0 : 0 < q)
    (hq1 : q ≠ 1) (n : ℕ) (S : ℕ → ℕ → ℝ)
    (hS : ∀ (m : ℕ) (x : ℝ), qBracket q x ^ m = ∑ k ∈ range (m + 1),
      q ^ (k * (k - 1) / 2) * S m k * ∏ j ∈ range k, qBracket q (x - j)) :
    carlitzBetaPoly q n 0 + q * carlitzBetaPoly q (n + 1) 0 = ∑ k ∈ range (n + 1),
      (-1 : ℝ) ^ k * (∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) / qBracket q ((k : ℝ) + 2) * S n k
    := by
  have expand : qLinearFactor q 0 ^ n = ∑ k ∈ range (n + 1),
      S n k • (q ^ (k * (k - 1) / 2) • qFallingPoly q k) := by
    apply eq_of_eval_qpow_eq hq0 hq1
    intro N
    simp only [eval_pow, eval_finsetSum, eval_smul, smul_eq_mul,
      eval_qLinearFactor hq0 hq1, Nat.cast_zero, sub_zero, eval_qFallingPoly hq0 hq1]
    rw [hS n N]
    exact sum_congr rfl fun k _ => by ring
  have moment (r : ℕ) (hr : 0 < r) : extendedCarlitzBetaPoly q r n 0 =
      ∑ k ∈ range (n + 1), S n k *
        (((-1 : ℝ) ^ k * ∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) *
          ∑ l ∈ range r, q ^ (l * k) * (∏ j ∈ range l, qBracket q ((r : ℝ) - 1 - j)) /
            ∏ j ∈ range (l + 1), qBracket q (((k + r : ℕ) : ℝ) - j)) := by
    rw [← qMoment_qLinearFactor_pow hq0 hq1 hr, expand, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, qMoment_qFallingPoly hq0 hq1 hr, smul_eq_mul]
  have orderTwo : extendedCarlitzBetaPoly q 2 n 0 =
      carlitzBetaPoly q n 0 + (q - 1) * carlitzBetaPoly q (n + 1) 0 := by
    simpa only [neg_zero, Real.rpow_zero, one_mul, extendedCarlitzBetaPoly_one hq0 hq1]
      using extendedCarlitzBetaPoly_succ q 1 n 0
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have combine : carlitzBetaPoly q n 0 + q * carlitzBetaPoly q (n + 1) 0 =
      (q * extendedCarlitzBetaPoly q 2 n 0 - extendedCarlitzBetaPoly q 1 n 0) / (q - 1) := by
    rw [orderTwo, extendedCarlitzBetaPoly_one hq0 hq1, eq_div_iff hq]
    ring
  rw [combine, moment 1 (by decide), moment 2 (by decide), mul_sum,
    ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have hb (j : ℕ) : (q - 1) * qBracket q j = q ^ j - 1 := by
    have h := qBracket_sub hq0 hq1 (j : ℝ) 0
    simp only [sub_zero, Real.rpow_zero, one_mul, Real.rpow_natCast] at h
    rw [mul_comm, h, div_mul_cancel₀ _ hq]
  have hstep : qBracket q ((k : ℝ) + 2) = qBracket q ((k : ℝ) + 1) + q ^ (k + 1) := by
    have h : qBracket q ((k + 2 : ℕ) : ℝ) = qBracket q ((k + 1 : ℕ) : ℝ) + q ^ (k + 1) := by
      apply mul_left_cancel₀ hq
      rw [mul_add, hb, hb, show k + 2 = k + 1 + 1 from rfl, pow_succ]
      ring
    exact_mod_cast h
  have hne (j : ℕ) (hj : 0 < j) : qBracket q j ≠ 0 := by
    intro h
    have hz := hb j
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hz
    exact hq1 ((pow_eq_one_iff_of_nonneg hq0.le hj.ne').mp hz)
  have h1 : qBracket q ((k : ℝ) + 1) ≠ 0 := by exact_mod_cast hne (k + 1) (by omega)
  have h2 : qBracket q ((k : ℝ) + 2) ≠ 0 := by exact_mod_cast hne (k + 2) (by omega)
  norm_num [sum_range_succ, prod_range_succ, Nat.cast_add, qBracket_one hq1]
  rw [show (k : ℝ) + 2 - 1 = (k : ℝ) + 1 by ring]
  field_simp
  rw [pow_succ] at hstep
  linear_combination -((∏ j ∈ range k, qBracket q ((j : ℝ) + 1)) * S n k) * hstep

end QStirling

end MetaMathlibExt
