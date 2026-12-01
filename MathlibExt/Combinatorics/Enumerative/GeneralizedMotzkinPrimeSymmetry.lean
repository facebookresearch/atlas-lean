/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CentralTrinomialPrimeSymmetry
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Reflection of generalized Motzkin numbers modulo a prime

Combining three reflected central trinomial coefficients gives a reflection about
`(p - 3) / 2` for the generalized Motzkin numbers. If the off-center coefficient
vanishes modulo `p`, the reflection follows directly from the constant term.

## References

- [Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*](
  https://math.colgate.edu/~integers/aa22/aa22.pdf), Theorem 2.
-/

namespace MetaMathlibExt

namespace generalizedMotzkin_mod_prime_symmetry

open LaurentPolynomial

-- When the off-center coefficient vanishes, only the constant part of each factor remains.
private theorem cast_motzkin_of_cast_a_eq_zero (a b : ℤ) (p n : ℕ)
    (ha : (a : ZMod p) = 0) : (generalizedMotzkin a b n : ZMod p) = (b : ZMod p) ^ n := by
  let reduce := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))
  have hmap : reduce (trinomialLaurent a b) = C (b : ZMod p) := by
    unfold trinomialLaurent
    rw [← single_eq_C_mul_T a (-1), ← single_eq_C_mul_T a 1, ← single_eq_C b]
    simp only [reduce, map_add, AddMonoidAlgebra.mapRingHom_single]
    simp only [single_eq_C_mul_T, T_zero, mul_one]
    change C (a : ZMod p) * T (-1) + C (b : ZMod p) + C (a : ZMod p) * T 1 = _
    simp [ha]
  have htwo : reduce (T 2) = (T 2 : LaurentPolynomial (ZMod p)) := by
    change reduce (AddMonoidAlgebra.single 2 (1 : ℤ)) = AddMonoidAlgebra.single 2 1
    simp only [reduce, AddMonoidAlgebra.mapRingHom_single, map_one]
  change (Int.castRingHom (ZMod p)) ((trinomialLaurent a b ^ n * (1 - T 2)).coeff 0) = _
  rw [← AddMonoidAlgebra.coeff_mapRingHom]
  change (reduce (trinomialLaurent a b ^ n * (1 - T 2))).coeff 0 = _
  rw [map_mul, map_pow, hmap, map_sub, map_one, htwo, mul_sub, mul_one,
    ← (C (R := ZMod p)).map_pow, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, C_apply, AddMonoidAlgebra.coeff_single]
  norm_num [Finsupp.single_apply]

end generalizedMotzkin_mod_prime_symmetry

/-- **Reflection symmetry of generalized Motzkin numbers modulo $p$.** For integers $a$, $b$ let
$M_r$ be the constant term of $(a x^{-1} + b + a x)^r (1 - x^2)$, the generalized Motzkin number.
Let $p > 3$ be a prime and $k$ a natural number with $k \le (p - 3)/2$. Then
$$
M_{p-3-k} \equiv (b^2 - 4a^2)^{(p-3)/2 - k} \, M_k \pmod p.
$$

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Theorem 2. -/
public theorem generalizedMotzkin_mod_prime_symmetry
    (a b : ℤ) (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hk : k ≤ (p - 3) / 2) :
    generalizedMotzkin a b (p - 3 - k) ≡
      (b ^ 2 - 4 * a ^ 2) ^ ((p - 3) / 2 - k) * generalizedMotzkin a b k
      [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (ne_of_gt hp2)
  have hp' : p = 2 * m + 1 := by omega
  have hhalf : (p - 3) / 2 = m - 1 := by omega
  by_cases hmid : k = m - 1
  · have hindex : p - 3 - k = k := by omega
    have hexp : (p - 3) / 2 - k = 0 := by omega
    rw [hindex, hexp, pow_zero, one_mul]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  let M (i : ℕ) : ZMod p := generalizedMotzkin a b i
  let C (i : ℕ) : ZMod p := centralTrinomial a b i
  let D : ZMod p := (b : ZMod p) ^ 2 - 4 * (a : ZMod p) ^ 2
  let e : ℕ := (p - 3) / 2 - k
  change M (p - 3 - k) = D ^ e * M k
  by_cases ha : (a : ZMod p) = 0
  · have hcast (i : ℕ) : M i = (b : ZMod p) ^ i :=
      generalizedMotzkin_mod_prime_symmetry.cast_motzkin_of_cast_a_eq_zero a b p i ha
    have hD : D = (b : ZMod p) ^ 2 := by simp [D, ha]
    rw [hcast, hcast, hD, ← pow_mul, ← pow_add]
    congr 1
    dsimp [e]
    omega
  have htwo : (2 : ZMod p) ≠ 0 := fun h =>
    (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hscale : 2 * (a : ZMod p) ^ 2 ≠ 0 := mul_ne_zero htwo (pow_ne_zero _ ha)
  have relation (i : ℕ) :
      2 * (a : ZMod p) ^ 2 * M i = -D * C i + 2 * (b : ZMod p) * C (i + 1) - C (i + 2) := by
    have h := congrArg (fun x : ℤ => (x : ZMod p))
      (generalizedMotzkin_centralTrinomial_relation a b i)
    push_cast at h
    rw [show 4 * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = -D by dsimp [D]; ring] at h
    exact h
  have mirror (i : ℕ) (hi : i ≤ (p - 1) / 2) :
      C (p - 1 - i) = D ^ ((p - 1) / 2 - i) * C i := by
    have h := centralTrinomial_mod_prime_symmetry a b p i hp hp2 hi
    rw [← ZMod.intCast_eq_intCast_iff] at h
    push_cast at h
    exact h
  have hm' : (p - 1) / 2 = m := by omega
  have t₂ := mirror (k + 2) (by omega)
  have t₁ := mirror (k + 1) (by omega)
  have t₀ := mirror k (by omega)
  have he : 1 ≤ e := by dsimp [e]; omega
  rw [show p - 1 - (k + 2) = p - 3 - k by omega,
    show (p - 1) / 2 - (k + 2) = e - 1 by dsimp [e]; omega] at t₂
  rw [show p - 1 - (k + 1) = p - 3 - k + 1 by omega,
    show (p - 1) / 2 - (k + 1) = e by dsimp [e]; omega] at t₁
  rw [show p - 1 - k = p - 3 - k + 2 by omega,
    show (p - 1) / 2 - k = e + 1 by dsimp [e]; omega] at t₀
  have hpow : D ^ (e - 1) * D = D ^ e := by
    rw [← pow_succ, show e - 1 + 1 = e by omega]
  apply mul_left_cancel₀ hscale
  rw [relation (p - 3 - k), t₂, t₁, t₀, pow_succ D e]
  calc
    _ = -(D ^ (e - 1) * D) * C (k + 2) +
        D ^ e * (2 * (b : ZMod p) * C (k + 1) - D * C k) := by ring
    _ = D ^ e * (-D * C k + 2 * (b : ZMod p) * C (k + 1) - C (k + 2)) := by
      rw [hpow]
      ring
    _ = _ := by rw [← relation k]; ring

end MetaMathlibExt
