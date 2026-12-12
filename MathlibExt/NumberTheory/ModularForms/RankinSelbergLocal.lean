/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# The local Rankin–Selberg identity for a Hecke recurrence

Let `t, q ∈ ℂ` and let `b₀ = 1`, `b₁ = t` and `b_{k+2} = t b_{k+1} - q b_k`. Then, as formal power
series in `X`,
`(Σ b_k X^k) (Σ (-1)^k b_k X^k) (Σ q^j X^{2j})² = (Σ b_j² X^{2j}) (Σ q^{2j} X^{4j})`.
This module proves only this identity of formal power series.

For a normalized weight-two Hecke eigenform `f` of level `N` with trivial character, the
coefficients `b_k = a(p^k)` at a prime `p` satisfy the recurrence with `t = a(p)`, and with `q = p`
for `p ∤ N` and `q = 0` for `p ∣ N`. In `X = p^{-s}` the identity then has the shape of the local
factor at `p` of `L(f, s) L(f ⊗ λ, s) ζ_N(2s - 1)² = R(2s) ζ_N(4s - 2)`, where `λ` is the Liouville
function, `ζ_N` is `ζ` with the Euler factors at the primes dividing `N` omitted, and
`R(w) = Σ a(n)² n^{-w}` is the Rankin–Selberg series of `f`. Neither the identification with Euler
factors nor the global identity of `L`-functions is proved here.

## Proof

Each of the five series times an explicit polynomial is `1` (or `1 + qX²` for the series of the
`b_j²`, by `b_{k+3}² - (t² - q) b_{k+2}² + q (t² - q) b_{k+1}² - q³ b_k² = 0`), and the product of
those polynomials is a unit for both sides.

## Main results

* `MetaMathlibExt.rankinSelberg_local_identity`.
-/

@[expose] public section

namespace MetaMathlibExt

open PowerSeries
open scoped PowerSeries

namespace RankinSelbergLocal

variable {t q : ℂ} {b : ℕ → ℂ}

-- `coeff (n + 1) (C c * X * φ) = c * coeff n φ` and its powers.
private lemma coeff_C_mul_X_pow_mul (c : ℂ) (j n : ℕ) (φ : ℂ⟦X⟧) :
    coeff n (C c * X ^ j * φ) = if j ≤ n then c * coeff (n - j) φ else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

-- The squares of a Hecke recurrence satisfy a linear recurrence of order three.
private lemma sq_rec (hrec : ∀ k, b (k + 2) = t * b (k + 1) - q * b k) (k : ℕ) :
    b (k + 3) ^ 2 - (t ^ 2 - q) * b (k + 2) ^ 2 + q * (t ^ 2 - q) * b (k + 1) ^ 2 -
      q ^ 3 * b k ^ 2 = 0 := by
  have h2 := hrec k
  have h3 := hrec (k + 1)
  rw [h3, h2]
  ring

/-- If `c 0 = 1`, `c 1 = -a` and `c (k + 2) = -a * c (k + 1) - r * c k` for all `k`, then
`(Σ c_k X^k) (1 + aX + rX²) = 1`. -/
private lemma mk_mul_quad_eq_one {c : ℕ → ℂ} {a r : ℂ} (h0 : c 0 = 1) (h1 : c 1 = -a)
    (hrec : ∀ k, c (k + 2) = -a * c (k + 1) - r * c k) :
    mk c * (1 + C a * X + C r * X ^ 2) = 1 := by
  ext n
  rw [mul_comm, add_mul, add_mul, one_mul, map_add, map_add,
    show C a * X = C a * X ^ 1 by rw [pow_one], coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul,
    coeff_one]
  rcases n with _ | _ | n
  · simp [h0]
  · simp [h0, h1]
  · simp only [coeff_mk, show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega, ↓reduceIte,
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
      show n + 2 ≠ 0 by omega, hrec n]
    ring

-- `(Σ b_k X^k) (1 - tX + qX²) = 1`.
private lemma mk_mul_eq_one (h0 : b 0 = 1) (h1 : b 1 = t)
    (hrec : ∀ k, b (k + 2) = t * b (k + 1) - q * b k) :
    mk b * (1 - C t * X + C q * X ^ 2) = 1 := by
  have h := mk_mul_quad_eq_one (a := -t) (r := q) h0 (by rw [h1, neg_neg])
    fun k => by rw [hrec k, neg_neg]
  simpa [sub_eq_add_neg] using h

-- `(Σ (-1)^k b_k X^k) (1 + tX + qX²) = 1`.
private lemma mk_neg_mul_eq_one (h0 : b 0 = 1) (h1 : b 1 = t)
    (hrec : ∀ k, b (k + 2) = t * b (k + 1) - q * b k) :
    mk (fun k => (-1) ^ k * b k) * (1 + C t * X + C q * X ^ 2) = 1 := by
  refine mk_mul_quad_eq_one (by simp [h0]) (by simp [h1]) fun k => ?_
  rw [hrec k, pow_succ, pow_succ]
  ring

-- `(Σ q^j X^{2j}) (1 - qX²) = 1`.
private lemma mk_even_mul_eq_one (q : ℂ) :
    mk (fun k => if Even k then q ^ (k / 2) else 0) * (1 - C q * X ^ 2) = 1 := by
  have h := mk_mul_quad_eq_one (c := fun k => if Even k then q ^ (k / 2) else 0) (a := 0)
    (r := -q) (by simp) (by simp) fun k => by
      simp only [Nat.even_add, even_two, iff_true, neg_zero, zero_mul, zero_sub, neg_mul, neg_neg]
      split_ifs
      · rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]; ring
      · ring
  simpa [sub_eq_add_neg] using h

-- `(Σ q^{2j} X^{4j}) (1 - q²X⁴) = 1`.
private lemma mk_four_mul_eq_one (q : ℂ) :
    mk (fun k => if 4 ∣ k then q ^ (k / 2) else 0) * (1 - C q ^ 2 * X ^ 4) = 1 := by
  ext n
  rw [mul_comm, sub_mul, one_mul, map_sub, ← map_pow, coeff_C_mul_X_pow_mul, coeff_one]
  by_cases hn4 : 4 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [coeff_mk, hn4, ↓reduceIte, show m + 4 - 4 = m by omega,
      show m + 4 ≠ 0 by omega, show 4 ∣ m + 4 ↔ 4 ∣ m by omega]
    split_ifs with hm
    · rw [show (m + 4) / 2 = m / 2 + 2 by omega, pow_add]; ring
    · ring
  · interval_cases n <;> simp

-- The series of the `b_j²`: `(Σ b_j² X^{2j}) (1 - qX²)(1 - tX + qX²)(1 + tX + qX²) = 1 + qX²`.
private lemma mk_sq_mul_eq (h0 : b 0 = 1) (h1 : b 1 = t)
    (hrec : ∀ k, b (k + 2) = t * b (k + 1) - q * b k) :
    mk (fun k => if Even k then b (k / 2) ^ 2 else 0) *
        ((1 - C q * X ^ 2) * ((1 - C t * X + C q * X ^ 2) * (1 + C t * X + C q * X ^ 2))) =
      1 + C q * X ^ 2 := by
  have hb2 : b 2 = t ^ 2 - q := by rw [hrec 0, h1, h0]; ring
  have hpoly : ((1 - C q * X ^ 2) * ((1 - C t * X + C q * X ^ 2) * (1 + C t * X + C q * X ^ 2)) :
      ℂ⟦X⟧) = 1 - C (t ^ 2 - q) * X ^ 2 + C (q * (t ^ 2 - q)) * X ^ 4 - C (q ^ 3) * X ^ 6 := by
    simp only [map_sub, map_mul, map_pow]; ring
  rw [hpoly]
  ext n
  rw [mul_comm]
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_C_mul_X_pow_mul, coeff_one,
    coeff_mk]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases m with _ | _ | _ | m
    · simp [h0]
    · simp [h0, h1]
    · simp [h0, h1, hb2, show Even 4 from ⟨2, rfl⟩]; ring
    · simp only [show 2 ≤ 2 * (m + 3) by omega, show 4 ≤ 2 * (m + 3) by omega,
        show 6 ≤ 2 * (m + 3) by omega, ↓reduceIte, even_two_mul,
        show 2 * (m + 3) - 2 = 2 * (m + 2) by omega, show 2 * (m + 3) - 4 = 2 * (m + 1) by omega,
        show 2 * (m + 3) - 6 = 2 * m by omega, Nat.mul_div_cancel_left _ two_pos,
        show 2 * (m + 3) ≠ 0 by omega, coeff_C_mul, coeff_X_pow,
        show 2 * (m + 3) ≠ 2 by omega, mul_zero]
      linear_combination sq_rec hrec m
  · clear hpoly hrec hb2 h0 h1
    split_ifs <;> simp_all only [Nat.even_iff] <;> first | omega | simp

end RankinSelbergLocal

open RankinSelbergLocal in
/-- **The local Rankin–Selberg identity.** Let `t, q ∈ ℂ` and let `b : ℕ → ℂ` satisfy `b 0 = 1`,
`b 1 = t` and `b (k + 2) = t b (k + 1) - q b k`. Then, as formal power series,
`(Σ b_k X^k) (Σ (-1)^k b_k X^k) (Σ q^j X^{2j})² = (Σ b_j² X^{2j}) (Σ q^{2j} X^{4j})`.

For a normalized weight-two Hecke eigenform `f` of level `N` with trivial character, so that
`a(1) = 1`, `a(p^{k+2}) = a(p) a(p^{k+1}) - p a(p^k)` for primes `p ∤ N` and
`a(p^{k+2}) = a(p) a(p^{k+1})` for primes `p ∣ N`, the sequence `b_k = a(p^k)` satisfies the
hypotheses with `t = a(p)`, and with `q = p` for `p ∤ N` and `q = 0` for `p ∣ N`. In `X = p^{-s}`
the identity then has the shape of the local factor at `p` of
`L(f, s) L(f ⊗ λ, s) ζ_N(2s - 1)² = R(2s) ζ_N(4s - 2)`, where `λ` is the Liouville function, `ζ_N`
is `ζ` with the Euler factors at the primes dividing `N` omitted, and `R(w) = Σ a(n)² n^{-w}` is
the Rankin–Selberg series of `f`. The theorem proves only the identity of formal power series; it
does not identify these series with Euler factors or prove a global identity of `L`-functions.

Source: recomputed from the Hecke recurrence. With `t = α + β` and `q = αβ`, it is the classical
`Σ b_k² Y^k = (1 + qY) / ((1 - α²Y)(1 - qY)(1 - β²Y))` together with
`(Σ b_k X^k)(Σ (-1)^k b_k X^k) = 1 / ((1 - α²X²)(1 - β²X²))`. -/
theorem rankinSelberg_local_identity {t q : ℂ} {b : ℕ → ℂ} (h0 : b 0 = 1) (h1 : b 1 = t)
    (hrec : ∀ k, b (k + 2) = t * b (k + 1) - q * b k) :
    mk b * mk (fun k => (-1) ^ k * b k) * mk (fun k => if Even k then q ^ (k / 2) else 0) ^ 2 =
      mk (fun k => if Even k then b (k / 2) ^ 2 else 0) *
        mk (fun k => if 4 ∣ k then q ^ (k / 2) else 0) := by
  have e1 := mk_mul_eq_one h0 h1 hrec
  have e2 := mk_neg_mul_eq_one h0 h1 hrec
  have e3 := mk_even_mul_eq_one q
  have e4 := mk_four_mul_eq_one q
  have e5 := mk_sq_mul_eq h0 h1 hrec
  set A := mk b
  set A' := mk (fun k => (-1) ^ k * b k)
  set Z := mk (fun k => if Even k then q ^ (k / 2) else 0)
  set B := mk (fun k => if Even k then b (k / 2) ^ 2 else 0)
  set Z' := mk (fun k => if 4 ∣ k then q ^ (k / 2) else 0)
  set u : ℂ⟦X⟧ := 1 - C t * X + C q * X ^ 2
  set v : ℂ⟦X⟧ := 1 + C t * X + C q * X ^ 2
  set w : ℂ⟦X⟧ := 1 - C q * X ^ 2
  have hL : A * A' * Z ^ 2 * (u * v * w ^ 2) = 1 := by
    linear_combination (A' * v * (Z * w) ^ 2) * e1 + (Z * w) ^ 2 * e2 + (Z * w + 1) * e3
  have hR : B * Z' * (u * v * w ^ 2) = 1 := by
    linear_combination (Z' * w) * e5 + e4
  linear_combination (-(A * A' * Z ^ 2)) * hR + (B * Z') * hL

end MetaMathlibExt
