/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP

/-!
# Generalized Motzkin numbers with a small last digit

For integer weights `a`, `b` and a prime `p > 2` not dividing `b^2 - 4*a^2`, write
`n = q * p + n₀` with `n₀ < p - 2`. To obtain the scaled Motzkin congruence, express
`2*a^2*M_n` as a linear combination of three consecutive central trinomial coefficients.
None of the three indices carries into `q`, so all three terms have the same digit factor `T_q`.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  INTEGERS 26 (2026), Article A22, pp. 1–18, Proposition 5(i) (p. 10).
  The proof uses the relation in Proposition 1 (p. 4) and the single-digit step of
  Proposition 4 (pp. 8–9), factoring out the common prefix as in the no-carry case of
  Lemma 1 (pp. 9–10). https://math.colgate.edu/~integers/aa22/aa22.pdf
* Joel A. Henningsen and Armin Straub, *Generalized Lucas congruences and linear p-schemes*,
  Advances in Applied Mathematics 141 (2022), Article 102409, 20 pp., Corollary 3.1,
  the Lucas congruence cited by Kohen. https://doi.org/10.1016/j.aam.2022.102409
-/

namespace MetaMathlibExt

/-- **Generalized Motzkin numbers modulo $p$ with last digit below $p - 2$.** For integers $a$, $b$
let $T_r$ and $M_r$ be the constant terms of $(a x^{-1} + b + a x)^r$ and of
$(a x^{-1} + b + a x)^r (1 - x^2)$, the generalized central trinomial coefficients and generalized
Motzkin numbers. Let $p > 2$ be a prime with $b^2 - 4a^2 \not\equiv 0 \pmod p$, and let
$q$, $n_0$ be natural numbers with $n_0 < p - 2$. If $n = qp + n_0$, then
$$
2a^2 M_n \equiv 2a^2 \, T_q \, M_{n_0} \pmod p.
$$

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Proposition 5(i). -/
public theorem generalizedMotzkin_digit_below_prime_minus_two
    (a b : ℤ) (p q n₀ n : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hdisc : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p]))
    (hn₀ : n₀ < p - 2) (hn : n = q * p + n₀) :
    2 * a ^ 2 * generalizedMotzkin a b n ≡
      2 * a ^ 2 * centralTrinomial a b q * generalizedMotzkin a b n₀
      [ZMOD p] := by
  -- The discriminant hypothesis is retained from Proposition 5 but is not needed here.
  have _ := hdisc
  subst n
  let T := centralTrinomial a b
  have hshift (i : ℕ) (hi : i ≤ 2) :
      T (q * p + n₀ + i) ≡ T q * T (n₀ + i) [ZMOD p] := by
    simpa only [T, centralTrinomial, trinomialLaurent, linearLaurent, Nat.add_assoc] using
      LaurentPolynomial.coeff_zero_linearLaurent_pow_append_digit a b a hp q (n₀ + i) (by omega)
  rw [mul_assoc (2 * a ^ 2) (T q), mul_left_comm (2 * a ^ 2) (T q),
    generalizedMotzkin_centralTrinomial_relation, generalizedMotzkin_centralTrinomial_relation]
  have h := (((hshift 0 (by decide)).mul_left (4 * a ^ 2 - b ^ 2)).add
    ((hshift 1 (by decide)).mul_left (2 * b))).sub (hshift 2 (by decide))
  simp only [Nat.add_zero] at h
  calc
    _ ≡ _ [ZMOD p] := h
    _ = _ := by ring

end MetaMathlibExt
