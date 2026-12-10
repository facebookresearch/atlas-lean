/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.KroneckerQExpansion

/-!
# The Kronecker congruence for the modular polynomial

For a prime `p`, `Φ_p(X, Y) ≡ (X^p - Y)(X - Y^p) (mod p)`
(`ModularCurve.ModularPolynomialData.map_zmod_eq`). Both sides agree after substituting `X = j̄`,
the reduction modulo `p` of the `q`-expansion of `j`
(`ModularCurve.ModularPolynomialData.map_eval₂_jqInt_zmod`), and `j̄ = q⁻¹ + ⋯` is transcendental
over `𝔽_p`, since a nonzero `P ∈ 𝔽_p[X]` of degree `d` gives `P(j̄) = P_d q^{-d} + ⋯`.

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (22 March 2017), Theorem 6.1,
  p. 88, and the last paragraph of its proof, p. 90.
-/

@[expose] public section

open Polynomial

namespace ModularCurve

/-- The reduction `j̄` of `j` modulo `p`: coefficient `1` at `q⁻¹`, none below. -/
private theorem jqInt_zmod_low (p : ℕ) [Fact p.Prime] :
    (coeffMap (Int.castRingHom (ZMod p)) jqInt).coeff (-1) = 1 ∧
      ∀ k < -1, (coeffMap (Int.castRingHom (ZMod p)) jqInt).coeff k = 0 := by
  constructor
  · have h1 : ((coeffMap (Int.castRingHom ℚ) jqInt).coeff (-1)) = 1 := by
      rw [coeffMap_jqInt, coeff_jq_neg_one]
    rw [coeffMap_coeff] at h1 ⊢
    have : jqInt.coeff (-1) = 1 := Int.cast_injective (α := ℚ) (by simpa using h1)
    rw [this, map_one]
  · intro k hk
    have h1 : ((coeffMap (Int.castRingHom ℚ) jqInt).coeff k) = 0 := by
      rw [coeffMap_jqInt, coeff_jq_of_lt hk]
    rw [coeffMap_coeff] at h1 ⊢
    have : jqInt.coeff k = 0 := Int.cast_injective (α := ℚ) (by simpa using h1)
    rw [this, map_zero]

/-- `j̄` is transcendental over `𝔽_p`: evaluation at `j̄` is injective on `𝔽_p[X]`. -/
private theorem eval₂_jqInt_zmod_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (eval₂RingHom (HahnSeries.C : ZMod p →+* LaurentSeries (ZMod p))
      (coeffMap (Int.castRingHom (ZMod p)) jqInt)) := by
  obtain ⟨h1, hlt⟩ := jqInt_zmod_low p
  set jF := coeffMap (Int.castRingHom (ZMod p)) jqInt
  have hjF : jF ≠ 0 := by rintro h; rw [h] at h1; exact one_ne_zero (h1.symm.trans rfl)
  have hord : jF.order = -1 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero))
      (not_lt.mp fun h => ?_)
    have := hlt _ h
    rw [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at this
    exact hjF this
  have hlead : jF.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, hord, h1]
  -- powers of `j̄`
  have hpow : ∀ k : ℕ, (jF ^ k).coeff (-(k : ℤ)) = 1 ∧ ∀ m < -(k : ℤ), (jF ^ k).coeff m = 0 := by
    intro k
    have hl : (jF ^ k).leadingCoeff = 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, hlead, one_mul]
    have ho : (jF ^ k).order = -(k : ℤ) := by rw [HahnSeries.order_pow, hord]; simp
    refine ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl], fun m hm => ?_⟩
    exact HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hm)
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  set d := P.natDegree
  have hcoeff : (eval₂RingHom HahnSeries.C jF P).coeff (-(d : ℤ)) = P.leadingCoeff := by
    rw [coe_eval₂RingHom, eval₂_eq_sum_range, HahnSeries.coeff_sum, Finset.sum_eq_single d]
    · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, (hpow d).1, smul_eq_mul, mul_one]; rfl
    · intro k hk hkd
      have hk' : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, (hpow k).2 _ (by omega), smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  rw [hP, HahnSeries.coeff_zero] at hcoeff
  exact hP0 (leadingCoeff_eq_zero.mp hcoeff.symm)

/-- Evaluation at `j̄` after reducing modulo `p`. -/
private theorem eval₂_jqInt_comp_map (p : ℕ) [Fact p.Prime] :
    (eval₂RingHom (HahnSeries.C : ZMod p →+* LaurentSeries (ZMod p))
        (coeffMap (Int.castRingHom (ZMod p)) jqInt)).comp
      (mapRingHom (Int.castRingHom (ZMod p))) =
    eval₂RingHom (Int.castRingHom (LaurentSeries (ZMod p)))
      (coeffMap (Int.castRingHom (ZMod p)) jqInt) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [eq_intCast, map_intCast]
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, Polynomial.map_X,
      coe_eval₂RingHom, eval₂_X]

/-- **Kronecker congruence for the modular polynomial.** Let `p` be a prime and `Φ_p ∈ ℤ[X][Y]`,
monic in `Y` of degree `p + 1` with `Φ_p(j, j(q^p)) = 0` (the polynomial of
`ModularPolynomialData p`, unique for prime `p` by `ModularPolynomialData.eq_of_prime`). Then
`Φ_p(X, Y) ≡ (X^p - Y)(X - Y^p) = X^{p+1} + Y^{p+1} - X^pY^p - XY (mod p)`: the reduction of
`Φ_p` modulo `p` is `(X^p - Y)(X - Y^p)` in `𝔽_p[X][Y]`.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (22 March 2017),
Theorem 6.1, p. 88 ("`F(X, Y) ≡ X^{p+1} + Y^{p+1} - X^pY^p - XY mod p`"), and the last paragraph
of its proof, p. 90. -/
theorem ModularPolynomialData.map_zmod_eq (p : ℕ) [hp : Fact p.Prime]
    (data : ModularPolynomialData p) :
    data.Φ.map (mapRingHom (Int.castRingHom (ZMod p))) = (C (X ^ p) - X) * (C X - X ^ p) := by
  apply Polynomial.map_injective _ (eval₂_jqInt_zmod_injective p)
  rw [Polynomial.map_map, eval₂_jqInt_comp_map, data.map_eval₂_jqInt_zmod p]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_pow, coe_eval₂RingHom, eval₂_X_pow, eval₂_X]
  ring

end ModularCurve
