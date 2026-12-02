/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ConstantTermDigitCarry
import MathlibExt.Combinatorics.Enumerative.CentralTrinomialPrimeSymmetry
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Zeros of generalized Motzkin numbers with last digit p − 2 or p − 1

For a prime `p > 2`, with `a`, the discriminant `b ^ 2 - 4 * a ^ 2`, and all
central trinomial coefficients at indices below `p` nonzero modulo `p`, the two-shift
constant-term formula determines the zeros at integers with last digit `p - 2` or `p - 1`.
The digit `m < p - 1` precedes the final block of `k` digits equal to `p - 1` and the last digit.
For last digit `p - 1`, reflection replaces `m` by `p - 2 - m` in the zero criterion.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  [INTEGERS 26 (2026), Article A22](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  pp. 1–18; Corollary 3 (p. 11, second and third cases), via Proposition 5 (pp. 10–11), Lemma 1
  (pp. 9–10), Propositions 1–2 (pp. 4–5), Theorem 1 (pp. 6–7), and Corollary 2 (p. 7).
* J. A. Henningsen and A. Straub, *Generalized Lucas congruences and linear p-schemes*,
  Advances in Applied Mathematics 141 (2022), Article 102409, pp. 1–20, Corollary 3.1,
  cited by Kohen for the digit-product congruence (Proposition 4, pp. 8–9).
* The base-digit recurrence specialization follows `prime_dvd_motzkin_prime_minus_two_iff`
  in `MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP`.
-/

namespace MetaMathlibExt

/-- **Zeros of generalized Motzkin numbers with last digit $p - 2$.** Let $a, b$ be integers and
let $p > 2$ be a prime with $a \not\equiv 0 \pmod p$ and $b^2 - 4a^2 \not\equiv 0 \pmod p$. Write
$T_r = T^{(a,b)}_r$ for the generalized central trinomial coefficients and suppose that
$T_r \not\equiv 0 \pmod p$ for every $r < p$. Let $q, m, k$ be natural numbers with $m < p - 1$
and let
$$n = \bigl((qp + m)p^k + p^k - 1\bigr)p + p - 2.$$
Then $p$ divides the generalized Motzkin number $M^{(a,b)}_n$ if and only if
$b T_m \equiv T_{p-1}^{k+1} T_{m+1} \pmod p$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Corollary 3. The hypothesis $a \not\equiv 0 \pmod p$ is implicit
in the paper, which cancels $2a^2$. -/
public theorem generalizedMotzkin_zero_digit_prime_minus_two
    (a b : ℤ) (p q m k n : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p]))
    (hdisc : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p]))
    (hT : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p]))
    (hm : m < p - 1)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + (p - 2)) :
    generalizedMotzkin a b n ≡ 0 [ZMOD p] ↔
      b * centralTrinomial a b m ≡
        centralTrinomial a b (p - 1) ^ (k + 1) *
          centralTrinomial a b (m + 1) [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b
  let T (r : ℕ) : ZMod p := centralTrinomial a b r
  let D : ZMod p := 4 * A ^ 2 - B ^ 2
  let c (i : ℕ) : ℤ := if i = 0 then 4 * a ^ 2 - b ^ 2 else if i = 1 then 2 * b else -1
  have ha' : A ≠ 0 := by
    simpa only [A, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using ha
  have h₂ : (2 : ZMod p) ≠ 0 := fun h =>
    (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hscale : 2 * A ^ 2 ≠ 0 := mul_ne_zero h₂ (pow_ne_zero _ ha')
  have hq : T q ≠ 0 := by
    simpa only [T, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using
      centralTrinomial_mod_prime_ne_zero a b p q hp hT
  have hstep : p - 2 + 1 = p - 1 := by omega
  have htop : p - 2 + 2 = p := by omega
  have hcast : ((p - 2 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub hp2.le, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
  have hlow : D * T (p - 2) + 2 * B * T (p - 1) = B * T (p - 1) := by
    have hrec := congrArg (Int.castRingHom (ZMod p)) (centralTrinomial_recurrence a b (p - 2))
    norm_num [htop, hstep, hcast] at hrec
    dsimp only [D, A, B, T]
    linear_combination hrec
  -- Only shift 2 crosses into the prefix, and then the last digit is 0.
  have hcarry : (4 * a ^ 2 - b ^ 2) * centralTrinomial a b n +
        2 * b * centralTrinomial a b (n + 1) - centralTrinomial a b (n + 2) ≡
      centralTrinomial a b q *
        (centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
          ((4 * a ^ 2 - b ^ 2) * centralTrinomial a b (p - 2) +
            2 * b * centralTrinomial a b (p - 1)) - centralTrinomial a b (m + 1)) [ZMOD p] := by
    have ha0 : a ≠ 0 := by
      intro h
      subst a
      exact ha (Int.ModEq.refl _)
    have h := constantTermLinearCombination_digit_decomposition a b a (.inl ha0) c
      2 p q m k (p - 2) n hp hp2 (by omega) (by omega) (by omega) hn
    simp only [← centralTrinomial_eq_linearLaurent] at h
    change (∑ i ∈ Finset.range 3, c i * centralTrinomial a b (n + i)) ≡
      centralTrinomial a b q *
        (centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
          (∑ i ∈ Finset.range (min 2 (p - (p - 2) - 1) + 1),
            c i * centralTrinomial a b (p - 2 + i)) +
          centralTrinomial a b (m + 1) *
            (∑ i ∈ Finset.Icc (p - (p - 2)) 2, c i * centralTrinomial a b (i - (p - (p - 2)))))
        [ZMOD p] at h
    have hgap : p - (p - 2) = 2 := by omega
    have hzero : centralTrinomial a b 0 = 1 := by
      rw [centralTrinomial_eq_linearLaurent, pow_zero, AddMonoidAlgebra.coeff_one_zero]
    simpa [c, hgap, Finset.sum_range_succ, hstep, hzero, sub_eq_add_neg] using h
  rw [← generalizedMotzkin_centralTrinomial_relation, ← ZMod.intCast_eq_intCast_iff] at hcarry
  push_cast at hcarry
  change 2 * A ^ 2 * (generalizedMotzkin a b n : ZMod p) =
    T q * (T m * T (p - 1) ^ k * (D * T (p - 2) + 2 * B * T (p - 1)) - T (m + 1)) at hcarry
  rw [hlow] at hcarry
  let u := T (p - 1) ^ (k + 1)
  have hsquare : T (p - 1) ^ 2 = 1 := by
    have h := centralTrinomial_prime_minus_one_sq a b p hp hdisc
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one] at h
    exact h
  have hu : u * u = 1 := by
    dsimp only [u]
    rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, hsquare, one_pow]
  have hfactor : T m * T (p - 1) ^ k * (B * T (p - 1)) = B * T m * u := by
    dsimp only [u]
    rw [pow_succ]
    ring
  rw [hfactor] at hcarry
  simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_mul, Int.cast_pow]
  change (generalizedMotzkin a b n : ZMod p) = 0 ↔ B * T m = u * T (m + 1)
  rw [← mul_eq_zero_iff_left hscale, hcarry, mul_eq_zero_iff_left hq, sub_eq_zero]
  constructor
  · intro h
    calc
      B * T m = (B * T m * u) * u := by rw [mul_assoc, hu, mul_one]
      _ = u * T (m + 1) := by rw [h, mul_comm]
  · intro h
    calc
      B * T m * u = (u * T (m + 1)) * u := by rw [h]
      _ = T (m + 1) := by rw [mul_comm u (T (m + 1)), mul_assoc, hu, mul_one]

/-- **Zeros of generalized Motzkin numbers with last digit $p - 1$.** Let $a, b$ be integers and
let $p > 2$ be a prime with $a \not\equiv 0 \pmod p$ and $b^2 - 4a^2 \not\equiv 0 \pmod p$. Write
$T_r = T^{(a,b)}_r$ for the generalized central trinomial coefficients and suppose that
$T_r \not\equiv 0 \pmod p$ for every $r < p$. Let $q, m, k$ be natural numbers with $m < p - 1$,
let
$$n = \bigl((qp + m)p^k + p^k - 1\bigr)p + p - 1,$$
and let $\ell = p - 2 - m$. Then $p$ divides the generalized Motzkin number $M^{(a,b)}_n$ if and
only if $b T_\ell \equiv T_{p-1}^{k+1} T_{\ell+1} \pmod p$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Corollary 3. The hypothesis $a \not\equiv 0 \pmod p$ is implicit
in the paper, which cancels $2a^2$. -/
public theorem generalizedMotzkin_zero_digit_prime_minus_one
    (a b : ℤ) (p q m k n : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p]))
    (hdisc : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p]))
    (hT : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p]))
    (hm : m < p - 1)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + (p - 1)) :
    let ℓ := p - 2 - m
    generalizedMotzkin a b n ≡ 0 [ZMOD p] ↔
      b * centralTrinomial a b ℓ ≡
        centralTrinomial a b (p - 1) ^ (k + 1) *
          centralTrinomial a b (ℓ + 1) [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let ℓ := p - 2 - m
  let h := (p - 1) / 2
  let A : ZMod p := a
  let B : ZMod p := b
  let D : ZMod p := B ^ 2 - 4 * A ^ 2
  let T (r : ℕ) : ZMod p := centralTrinomial a b r
  let u := T (p - 1) ^ (k + 1)
  let c (i : ℕ) : ℤ := if i = 0 then 4 * a ^ 2 - b ^ 2 else if i = 1 then 2 * b else -1
  have ha' : A ≠ 0 := by
    simpa only [A, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using ha
  have h₂ : (2 : ZMod p) ≠ 0 := fun he =>
    (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp he))
  have hD : D ≠ 0 := by
    simpa only [D, A, B, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_sub,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hdisc
  have hq : T q ≠ 0 := by
    simpa only [T, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using
      centralTrinomial_mod_prime_ne_zero a b p q hp hT
  -- The shifts by 1 and 2 carry, leaving digits 0 and 1 respectively.
  have hcarry : 2 * a ^ 2 * generalizedMotzkin a b n ≡
      centralTrinomial a b q *
        (centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
          ((4 * a ^ 2 - b ^ 2) * centralTrinomial a b (p - 1)) +
          centralTrinomial a b (m + 1) * (2 * b - b)) [ZMOD p] := by
    have ha₀ : a ≠ 0 := by
      intro ha₀
      subst a
      exact ha (Int.ModEq.refl 0)
    have hd := constantTermLinearCombination_digit_decomposition a b a (.inl ha₀) c
      2 p q m k (p - 1) n hp hp2 (by omega) (by omega) (by omega) hn
    have hgap : p - (p - 1) = 1 := by omega
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    have hT₀ : centralTrinomial a b 0 = 1 := by
      rw [centralTrinomial_eq_linearLaurent, pow_zero, AddMonoidAlgebra.coeff_one_zero]
    have hT₁ : centralTrinomial a b 1 = b := by
      rw [centralTrinomial_eq_linearLaurent, pow_one, linearLaurent_coeff_zero]
    rw [generalizedMotzkin_centralTrinomial_relation]
    simpa [← centralTrinomial_eq_linearLaurent, c, hgap, hIcc, Finset.sum_range_succ,
      hT₀, hT₁, sub_eq_add_neg] using hd
  rw [← ZMod.intCast_eq_intCast_iff] at hcarry
  push_cast at hcarry
  have hscaled : 2 * A ^ 2 * (generalizedMotzkin a b n : ZMod p) =
      T q * (B * T (m + 1) - u * (D * T m)) := by
    dsimp only [A, B, T, u, D]
    rw [hcarry, pow_succ]
    ring
  -- A common power of D makes the reflection formula valid on either side of the middle.
  have hodd := hp.odd_of_ne_two (ne_of_gt hp2)
  have hreflect (r : ℕ) (hr : r ≤ p - 1) : D ^ h * T r = D ^ r * T (p - 1 - r) := by
    have hsym (s : ℕ) (hs : s ≤ h) : T (p - 1 - s) = D ^ (h - s) * T s := by
      have hh := centralTrinomial_mod_prime_symmetry a b p s hp hp2 hs
      rw [← ZMod.intCast_eq_intCast_iff] at hh
      push_cast at hh
      exact hh
    by_cases hlo : r ≤ h
    · rw [hsym r hlo, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlo]
    · obtain ⟨d, hd⟩ := hodd
      have hh : h = d := by dsimp only [h]; omega
      have hs : p - 1 - r ≤ h := by omega
      have he := hsym (p - 1 - r) hs
      rw [show p - 1 - (p - 1 - r) = r by omega] at he
      rw [he, ← mul_assoc, ← pow_add, show h + (h - (p - 1 - r)) = r by omega]
  have hm₁ : p - 1 - (m + 1) = ℓ := by dsimp only [ℓ]; omega
  have hm₀ : p - 1 - m = ℓ + 1 := by dsimp only [ℓ]; omega
  have hscaled' : D ^ h * (2 * A ^ 2 * (generalizedMotzkin a b n : ZMod p)) =
      (T q * D ^ (m + 1)) * (B * T ℓ - u * T (ℓ + 1)) := calc
    _ = T q * (B * (D ^ h * T (m + 1)) - u * (D * (D ^ h * T m))) := by
      rw [hscaled]
      ring
    _ = _ := by
      rw [hreflect (m + 1) (by omega), hreflect m (by omega), hm₁, hm₀, pow_succ D m]
      ring
  simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_mul, Int.cast_pow]
  change (generalizedMotzkin a b n : ZMod p) = 0 ↔ B * T ℓ = u * T (ℓ + 1)
  have hscale : 2 * A ^ 2 ≠ 0 := mul_ne_zero h₂ (pow_ne_zero _ ha')
  rw [← mul_eq_zero_iff_left hscale, ← mul_eq_zero_iff_left (pow_ne_zero h hD), hscaled',
    mul_eq_zero_iff_left (mul_ne_zero hq (pow_ne_zero _ hD)), sub_eq_zero]

end MetaMathlibExt
