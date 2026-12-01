/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Zeros of generalized Motzkin numbers with a small last digit

For a prime `p > 2` not dividing `b ^ 2 - 4 * a ^ 2`, assume that the generalized
central trinomial coefficients at indices below `p` are nonzero modulo `p`. If
`n = q * p + n₀` with `n₀ < p - 2`, all three shifted trinomial terms factor with
prefix `q`. When `a` vanishes modulo `p`, the Motzkin numbers instead reduce to
powers of `b` and cannot vanish.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  [INTEGERS 26 (2026), Article A22](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  pp. 1–18; Corollary 3 (p. 11, first case), via Proposition 5 (p. 10), Proposition 1 (p. 4),
  Proposition 4 (pp. 8–9) and the no-carry case of Lemma 1 (pp. 9–10).
* Joel A. Henningsen and Armin Straub, *Generalized Lucas congruences and linear p-schemes*,
  Advances in Applied Mathematics 141 (2022), Article 102409, 20 pp., Corollary 3.1,
  cited by Kohen for the digit-product congruence. https://doi.org/10.1016/j.aam.2022.102409
-/

namespace MetaMathlibExt

open LaurentPolynomial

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
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b
  simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  by_cases ha : A = 0
  · have hdisc' : B ^ 2 - 4 * A ^ 2 ≠ 0 := by
      simpa only [A, B, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_sub,
        Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hdisc
    have hb : B ≠ 0 := fun h => hdisc' (by simp [ha, h])
    let reduce := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))
    have hmapC (z : ℤ) : reduce (C z) = C (z : ZMod p) := by
      simp only [reduce, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single, Int.coe_castRingHom]
    have hmapT (i : ℤ) : reduce (T i) = T i := by
      simp only [reduce, T, AddMonoidAlgebra.mapRingHom_single, map_one]
    have hmap : reduce (trinomialLaurent a b) = C B := by
      simp only [trinomialLaurent, map_add, map_mul, hmapC, hmapT]
      change C A * T (-1) + C B + C A * T 1 = C B
      simp [ha]
    have hmot (r : ℕ) : (generalizedMotzkin a b r : ZMod p) = B ^ r := by
      unfold generalizedMotzkin
      change Int.castRingHom (ZMod p) _ = _
      rw [← AddMonoidAlgebra.coeff_mapRingHom]
      change (reduce (trinomialLaurent a b ^ r * (1 - T 2))).coeff 0 = _
      rw [map_mul, map_pow, hmap, map_sub, map_one, hmapT, ← map_pow, mul_sub, mul_one,
        AddMonoidAlgebra.coeff_sub, ← single_eq_C_mul_T, ← single_eq_C]
      simp [AddMonoidAlgebra.coeff_single, -single_eq_C_mul_T]
    simp only [hmot, pow_ne_zero _ hb]
  · let t (r : ℕ) : ZMod p := centralTrinomial a b r
    have hdigit (r : ℕ) : t r = ((p.digits r).map t).prod := by
      have h := (constantTerm_linearLaurent_pow_digits a b a a b p r hp).2
      rw [← ZMod.intCast_eq_intCast_iff] at h
      change t r = Int.castRingHom (ZMod p) (((p.digits r).map (centralTrinomial a b)).prod) at h
      rw [map_list_prod, List.map_map] at h
      exact h
    have hq : t q ≠ 0 := by
      rw [hdigit]
      refine List.prod_ne_zero fun hz => ?_
      obtain ⟨d, hd, htd⟩ := List.mem_map.mp hz
      apply hT d (Nat.digits_lt_base hp.one_lt hd)
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (htd.trans Int.cast_zero.symm)
    -- The zero, one, and two shifts all stay within the last digit.
    have hsplit (d : ℕ) (hd : d < p) : t (q * p + d) = t q * t d := by
      have hnpos : q * p + d ≠ 0 := by positivity
      have hdiv : (q * p + d) / p = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hd, zero_add]
      calc
        _ = ((p.digits (q * p + d)).map t).prod := hdigit _
        _ = _ := by
          rw [Nat.digits_eq_cons_digits_div hp.one_lt hnpos, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hd, hdiv, List.map_cons, List.prod_cons, ← hdigit, mul_comm]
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
    have htwo : (2 : ZMod p) ≠ 0 := fun h =>
      (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
    have hscale : 2 * A ^ 2 ≠ 0 := mul_ne_zero htwo (pow_ne_zero _ ha)
    rw [← mul_eq_zero_iff_left hscale, hfac, mul_eq_zero_iff_left hq, mul_eq_zero_iff_left hscale]

end MetaMathlibExt
