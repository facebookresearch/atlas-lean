/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ConstantTermDigitCarry
import Mathlib.Tactic.LinearCombination

/-!
# Generalized Motzkin numbers with last digit p − 2

In the three-term central trinomial expression for `2 * a ^ 2 * M_n`, only the shift by two
carries past the last digit. It increments `m` and replaces the trailing block by zeros.
The central trinomial recurrence at `p - 2` then combines the two terms that do not carry,
without dividing by the discriminant.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  [INTEGERS 26 (2026), Article A22](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  Proposition 5(ii) (pp. 10–11), using Proposition 1 and Lemma 1. The proof below uses
  Proposition 2 in place of the reflection identity to combine the two noncarrying terms.
-/

namespace MetaMathlibExt

/-- **Generalized Motzkin numbers modulo $p$ with last digit $p - 2$.** For integers $a$, $b$ let
$T_r$ and $M_r$ be the constant terms of $(a x^{-1} + b + a x)^r$ and of
$(a x^{-1} + b + a x)^r (1 - x^2)$, the generalized central trinomial coefficients and generalized
Motzkin numbers. Let $p > 2$ be a prime with $b^2 - 4a^2 \not\equiv 0 \pmod p$, and let
$q$, $m$, $k$ be natural numbers with $m < p - 1$. If $n = ((qp + m)p^k + p^k - 1)p + p - 2$, that
is, $n$ is obtained from $q$ by appending the base-$p$ digits $m$, then $k$ digits $p - 1$, then
$p - 2$, then
$$
2a^2 M_n \equiv T_q \left( b \, T_m \, T_{p-1}^{k+1} - T_{m+1} \right) \pmod p.
$$

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Proposition 5(ii). -/
public theorem generalizedMotzkin_digit_prime_minus_two
    (a b : ℤ) (p q m k n : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hdisc : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p])) (hm : m < p - 1)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + (p - 2)) :
    2 * a ^ 2 * generalizedMotzkin a b n ≡
      centralTrinomial a b q *
        (b * centralTrinomial a b m * centralTrinomial a b (p - 1) ^ (k + 1) -
          centralTrinomial a b (m + 1))
      [ZMOD p] := by
  -- Keep the source's discriminant hypothesis; no cancellation is needed.
  have _ := hdisc
  let A : ZMod p := a
  let B : ZMod p := b
  let T (r : ℕ) : ZMod p := centralTrinomial a b r
  let D : ZMod p := 4 * A ^ 2 - B ^ 2
  have hstep : p - 2 + 1 = p - 1 := by omega
  have htop : p - 2 + 2 = p := by omega
  have hcast : ((p - 2 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub hp2.le, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
  have hlow : D * T (p - 2) + 2 * B * T (p - 1) = B * T (p - 1) := by
    have hrec := congrArg (Int.castRingHom (ZMod p)) (centralTrinomial_recurrence a b (p - 2))
    norm_num [htop, hstep, hcast] at hrec
    dsimp only [D, A, B, T]
    linear_combination hrec
  -- The carried term has last digit zero, so its final digit factor is one.
  let c (i : ℕ) : ℤ := if i = 0 then 4 * a ^ 2 - b ^ 2 else if i = 1 then 2 * b else -1
  have hcarry : (4 * a ^ 2 - b ^ 2) * centralTrinomial a b n +
        2 * b * centralTrinomial a b (n + 1) - centralTrinomial a b (n + 2) ≡
      centralTrinomial a b q *
        (centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
          ((4 * a ^ 2 - b ^ 2) * centralTrinomial a b (p - 2) +
            2 * b * centralTrinomial a b (p - 1)) - centralTrinomial a b (m + 1)) [ZMOD p] := by
    have h := centralTrinomial_two_shift_digit_decomposition a b c
      p q m k (p - 2) n hp hp2 hm (by omega) hn
    have hgap : p - (p - 2) = 2 := by omega
    simpa [c, hgap, Finset.sum_range_succ, hstep, sub_eq_add_neg] using h
  rw [← generalizedMotzkin_centralTrinomial_relation, ← ZMod.intCast_eq_intCast_iff] at hcarry
  push_cast at hcarry
  change 2 * A ^ 2 * (generalizedMotzkin a b n : ZMod p) =
    T q * (T m * T (p - 1) ^ k * (D * T (p - 2) + 2 * B * T (p - 1)) - T (m + 1)) at hcarry
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  change 2 * A ^ 2 * (generalizedMotzkin a b n : ZMod p) =
    T q * (B * T m * T (p - 1) ^ (k + 1) - T (m + 1))
  rw [hcarry, hlow, pow_succ]
  ring

end MetaMathlibExt
