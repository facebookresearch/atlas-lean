/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ConstantTermDigitCarry
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Zeros of generalized Motzkin numbers with last digit p − 2

For a prime `p > 2`, with `a`, the discriminant `b ^ 2 - 4 * a ^ 2`, and all
central trinomial coefficients at indices below `p` nonzero modulo `p`, the two-shift
constant-term formula determines the zeros at integers with last digit `p - 2`. The digit
`m < p - 1` precedes the final block of `k` digits equal to `p - 1` and the last digit.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  [INTEGERS 26 (2026), Article A22](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  pp. 1–18; Corollary 3 (p. 11, second case), via Proposition 5 (pp. 10–11), Lemma 1
  (pp. 9–10), Propositions 1–2 (pp. 4–5), and Corollary 2 (p. 7).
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
    have h := (constantTerm_linearLaurent_pow_digits a b a a b p q hp).2
    rw [← ZMod.intCast_eq_intCast_iff] at h
    change T q = Int.castRingHom (ZMod p) (((p.digits q).map (centralTrinomial a b)).prod) at h
    rw [map_list_prod, List.map_map] at h
    change T q = ((p.digits q).map T).prod at h
    rw [h]
    refine List.prod_ne_zero fun hz => ?_
    obtain ⟨d, hd, hTd⟩ := List.mem_map.mp hz
    apply hT d (Nat.digits_lt_base hp.one_lt hd)
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (hTd.trans Int.cast_zero.symm)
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
      simp [centralTrinomial, AddMonoidAlgebra.one_def, -LaurentPolynomial.single_eq_C_mul_T]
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

end MetaMathlibExt
