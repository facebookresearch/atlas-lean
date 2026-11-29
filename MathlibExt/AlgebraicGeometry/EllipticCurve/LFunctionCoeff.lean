/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from
`ZInQKernel/Contrib/OneProof/HRankV1/LFunctionEuler.lean` and
`ZInQKernel/Contrib/OneProof/HRankV1/Curve.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source files at commit
`da12dc6bb96c11475f537fada92c3ed37f178376`.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

import Mathlib.NumberTheory.Padics.RingHoms
import MathlibExt.RingTheory.DedekindDomain.AdicCompletionResidueField

/-!
# L-function coefficients of a Weierstrass curve: multiplicativity, and prime powers over ℚ

Mathlib's `WeierstrassCurve.LFunction` of a Weierstrass curve `W` over a number field `K` is the
formal Euler product, over the finite places `v` of `K`, of the local factors `1 / f_v(q_v⁻ˢ)`,
where `q_v` is the size of the residue field at `v` and `f_v` is the local polynomial read from a
minimal model of `W` over the integers of the completion `K_v`. This file shows:

* `WeierstrassCurve.isMultiplicative_LFunction`: for a Weierstrass curve over any number field,
  the coefficients of the L-function form a multiplicative arithmetic function.
* `WeierstrassCurve.LFunction_apply_prime_pow_add_two_of_hasGoodReduction`: for a Weierstrass curve
  `E` over `ℚ` and a prime `p` at which a minimal model of `E` over `ℤ_[p]` has good reduction,
  `a(p ^ (r + 2)) = a(p) a(p ^ (r + 1)) - p a(p ^ r)`.
* `WeierstrassCurve.LFunction_apply_prime_pow_of_not_hasGoodReduction`: for a Weierstrass curve `E`
  over `ℚ` and a prime `p` at which a minimal model of `E` over `ℤ_[p]` does not have good
  reduction, `a(p ^ r) = a(p) ^ r`.

The statements are model-independent: they assume nothing about the given equation of `E`, and
read the reduction type at `p` from the chosen minimal model `(E.baseChange ℚ_[p]).minimal ℤ_[p]`,
as Mathlib's local factors do. Mathlib reads the local factor at `p` from the completion of `ℚ` at
the place over `p`; the proofs compare it with `ℚ_[p]` through
`Rat.HeightOneSpectrum.adicCompletion.padicEquiv`, after showing that minimality and good reduction
pass along an isomorphism of fraction fields that matches the valuation rings, and that good
reduction does not depend on the choice of a minimal model.

## References

* J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006,
  https://www.jmilne.org/math/Books/ectext6.pdf: Chapter V, §4, p. 194 (the definition of
  `L(E, s)` as an Euler product over the primes, with the factor `(1 - a_p p⁻ˢ + p¹⁻²ˢ)⁻¹` at the
  primes of good reduction, where the display prints the exponent as `1 - s`, and
  `(1 - a_p p⁻ˢ)⁻¹` at the others), and Proposition 4.5, p. 198 (an Euler product of this form,
  with `2k = 2`, has multiplicative coefficients satisfying
  `c(p) c(p ^ r) = c(p ^ (r + 1)) + p c(p ^ (r - 1))` at the good primes and `c(p ^ r) = c(p) ^ r`
  at the others). Proposition 4.5 is stated there for the L-series of a modular form; its proof,
  pp. 198–199, uses only the shape of the Euler product, and its coefficient computation treats
  the last term of the good factor as `p ^ (2k - 1) (p⁻ˢ) ^ 2`.
-/

public section

noncomputable section

namespace WeierstrassCurve

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

/-! ### Values of products of local Euler factors at prime powers -/

/-- A Dirichlet convolution at a prime power `p ^ k`. -/
private theorem mul_apply_prime_pow (g h : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    (g * h) (p ^ k) = ∑ i ∈ Finset.range (k + 1), g (p ^ i) * h (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => g a * h b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Nat.pow_div (Finset.mem_range_succ_iff.mp hi) hp.pos]

/-- `f(q⁻ˢ)` vanishes at the positive powers of a prime `p ≠ q`. -/
private theorem ofPowerSeries_apply_prime_pow_of_ne {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q ≠ p) (f : PowerSeries ℤ) {i : ℕ} (hi : 0 < i) :
    ArithmeticFunction.ofPowerSeries q f (p ^ i) = 0 := by
  rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply']
  · rfl
  rintro ⟨a, ha⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp only [pow_zero] at ha
    exact hp.one_lt.ne' (Nat.pow_eq_one.mp ha.symm |>.resolve_right hi.ne')
  · have hdvd : q ∣ p ^ i := ha ▸ dvd_pow_self q ha0.ne'
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- A finite product of local factors `f_i(q_i⁻ˢ)` at a prime power `p ^ k`, for distinct primes
`q_i` and power series `f_i` with constant coefficient `1`: the factor at the index `i₀` with
`q_{i₀} = p` gives the `k`-th coefficient of `f_{i₀}`, and the others contribute nothing. -/
private theorem prod_ofPowerSeries_apply_prime_pow {ι : Type*} [DecidableEq ι] (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (f : ι → PowerSeries ℤ)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) {p : ℕ} (hp : p.Prime) (i₀ : ι)
    (hi₀ : q i₀ = p) (s : Finset ι) (k : ℕ) :
    (∏ i ∈ s, ArithmeticFunction.ofPowerSeries (q i) (f i)) (p ^ k) =
      if i₀ ∈ s then PowerSeries.coeff k (f i₀) else if k = 0 then 1 else 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ite_false, ArithmeticFunction.one_apply]
    by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_right (fun h => hk ((Nat.pow_eq_one.mp h).resolve_left hp.ne_one)),
        ite_eq_right hk]
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, mul_apply_prime_pow _ _ hp]
    by_cases hw0 : w = i₀
    · subst hw0
      rw [ite_eq_left (Finset.mem_insert_self w s), Finset.sum_eq_single k]
      · rw [Nat.sub_self, ih 0, ite_eq_right hw, ite_eq_left rfl, mul_one, ← hi₀,
          ArithmeticFunction.ofPowerSeries_apply_pow (hq w).one_lt]
      · intro i hi hik
        have hlt : 0 < k - i := by
          have := Finset.mem_range_succ_iff.mp hi
          omega
        rw [ih (k - i), ite_eq_right hw, ite_eq_right hlt.ne', mul_zero]
      · intro h
        exact absurd (Finset.mem_range_succ_iff.mpr le_rfl) h
    · have hqw : q w ≠ p := fun h => hw0 (hinj (h.trans hi₀.symm))
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, ih k, pow_zero, ArithmeticFunction.ofPowerSeries_apply_one, hf w,
          one_mul]
        simp only [Finset.mem_insert, Ne.symm hw0, false_or]
      · intro i _ hi0
        rw [ofPowerSeries_apply_prime_pow_of_ne (hq w) hp hqw _ (Nat.pos_of_ne_zero hi0),
          zero_mul]
      · intro h
        exact absurd (Finset.mem_range_succ_iff.mpr (Nat.zero_le k)) h

/-! ### The local polynomial and the local power series -/

section LocalPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The local power series has constant coefficient `1`. -/
private theorem constantCoeff_localPowerSeries (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  rw [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  simp

/-- The local polynomial has constant coefficient `1`. -/
private theorem coeff_localPolynomial_zero (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  rw [localPolynomial]
  split_ifs <;> simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> simp

/-- The local polynomial has no coefficient in degree `n ≥ 3`. -/
private theorem coeff_localPolynomial_eq_zero (W : WeierstrassCurve K) {n : ℕ} (hn : 3 ≤ n) :
    (W.localPolynomial R).coeff n = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : (1 : ℕ) ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  rw [localPolynomial]
  split_ifs <;> simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> simp [h0, h1, h2]

open Classical in
/-- The quadratic coefficient of the local polynomial is the size of the residue field if the
chosen minimal model has good reduction, and `0` otherwise. -/
private theorem coeff_localPolynomial_two (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 2 = if (W.minimal R).HasGoodReduction R then
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) else 0 := by
  rw [localPolynomial]
  split_ifs <;> simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> simp

end LocalPolynomial

/-- The coefficients of `1 / f` for `f = 1 + f₁ T + f₂ T²`: `g_{k+2} = g₁ g_{k+1} - f₂ g_k`. -/
private theorem coeff_invOfUnit_add_two (f : Polynomial ℤ) (h0 : f.coeff 0 = 1)
    (hdeg : ∀ n, 3 ≤ n → f.coeff n = 0) (k : ℕ) :
    PowerSeries.coeff (k + 2) (PowerSeries.invOfUnit (f : PowerSeries ℤ) 1) =
      PowerSeries.coeff 1 (PowerSeries.invOfUnit (f : PowerSeries ℤ) 1) *
          PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit (f : PowerSeries ℤ) 1) -
        f.coeff 2 * PowerSeries.coeff k (PowerSeries.invOfUnit (f : PowerSeries ℤ) 1) := by
  set g := PowerSeries.invOfUnit (f : PowerSeries ℤ) 1 with hg
  have hmul : (f : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [Polynomial.constantCoeff_coe, h0]; rfl)
  have h1 : PowerSeries.coeff 1 g = -f.coeff 1 := by
    rw [hg, PowerSeries.coeff_invOfUnit]
    simp [Finset.Nat.antidiagonal_succ, Polynomial.coeff_coe]
  have hk := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hk
  rw [← Finset.sum_subset (s₁ := Finset.range 3) (Finset.range_subset_range.mpr (by omega))
    (fun i _ hi => by
      rw [Finset.mem_range, not_lt] at hi
      rw [Polynomial.coeff_coe, hdeg i hi, zero_mul])] at hk
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_coe, h0,
    zero_add, one_mul, Nat.sub_zero] at hk
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  rw [e1, e2] at hk
  rw [h1]
  linear_combination hk

/-! ### Good reduction under a change between minimal models, and along an isomorphism -/

section Transport

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An element of the fraction field with valuation `1` is the image of a unit. -/
private theorem exists_unit_of_val_eq_one {x : K}
    (hx : valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1) :
    ∃ u : Rˣ, algebraMap R K u = x := by
  have hunit : ∀ r : R,
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) = 1 → IsUnit r := by
    intro r hr
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h := (valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) r).mpr
      hmem
    rw [hr] at h
    exact lt_irrefl _ h
  rcases ValuationRing.isInteger_or_isInteger R x with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨(hunit r (hr ▸ hx)).unit, hr⟩
  · have hr1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) = 1 := by
      rw [hr, map_inv₀, hx, inv_one]
    obtain ⟨u0, hu0⟩ := hunit r hr1
    refine ⟨u0⁻¹, ?_⟩
    have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; exact zero_ne_one hx
    have hmul : algebraMap R K ↑u0⁻¹ * algebraMap R K ↑u0 = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hu0, hr] at hmul
    exact (mul_inv_eq_one₀ hx0).mp hmul

/-- An element of the fraction field has valuation at most `1` exactly when it is integral. -/
private theorem val_le_one_iff_mem_range (z : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) z ≤ 1 ↔
      z ∈ Set.range (algebraMap R K) := by
  constructor
  · intro hz
    rcases ValuationRing.isInteger_or_isInteger R z with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r, hr⟩
    · by_cases hz0 : z = 0
      · exact ⟨0, by rw [hz0, map_zero]⟩
      have hpos : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) z :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz0)
      have hle : (valuation K (IsDiscreteValuationRing.maximalIdeal R) z)⁻¹ ≤ 1 := by
        rw [← map_inv₀, ← hr]
        exact valuation_le_one _ r
      have h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) z = 1 :=
        le_antisymm hz ((inv_le_one₀ hpos).mp hle)
      obtain ⟨u, hu⟩ := exists_unit_of_val_eq_one h1
      exact ⟨u, hu⟩
  · rintro ⟨r, rfl⟩
    exact valuation_le_one _ r

/-- A nonzero element of the fraction field has valuation `1` exactly when it and its inverse
are integral. -/
private theorem val_eq_one_iff_mem_range {z : K} (hz : z ≠ 0) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) z = 1 ↔
      z ∈ Set.range (algebraMap R K) ∧ z⁻¹ ∈ Set.range (algebraMap R K) := by
  rw [← val_le_one_iff_mem_range, ← val_le_one_iff_mem_range, map_inv₀]
  have hpos : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) z :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz)
  constructor
  · intro h
    rw [h, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ hpos).mp h2)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- Integrality is integrality of the five coefficients. -/
private theorem isIntegral_iff_mem_range (W : WeierstrassCurve K) :
    W.IsIntegral R ↔ W.a₁ ∈ Set.range (algebraMap R K) ∧ W.a₂ ∈ Set.range (algebraMap R K) ∧
      W.a₃ ∈ Set.range (algebraMap R K) ∧ W.a₄ ∈ Set.range (algebraMap R K) ∧
        W.a₆ ∈ Set.range (algebraMap R K) := by
  constructor
  · intro h
    exact ⟨⟨_, integralModel_a₁_eq R W⟩, ⟨_, integralModel_a₂_eq R W⟩,
      ⟨_, integralModel_a₃_eq R W⟩, ⟨_, integralModel_a₄_eq R W⟩, ⟨_, integralModel_a₆_eq R W⟩⟩
  · rintro ⟨h1, h2, h3, h4, h6⟩
    exact isIntegral_of_exists_lift R h1 h2 h3 h4 h6

/-- A minimal model has the largest valuation of `Δ` among integral models. -/
private theorem val_Δ_smul_le (W : WeierstrassCurve K) [hW : W.IsMinimal R]
    (C : VariableChange K) (hC : (C • W).IsIntegral R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
  have h1 : ((1 : VariableChange K) • W).IsIntegral R := by
    rw [one_smul]
    infer_instance
  have key : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) := by
    rcases le_total (valuation_Δ_aux R ((1 : VariableChange K) • W))
      (valuation_Δ_aux R (C • W)) with h' | h'
    · exact hW.val_Δ_maximal.2 hC h'
    · exact h'
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral (hW := hC),
    valuation_Δ_aux_eq_of_isIntegral (hW := h1), one_smul] at key
  exact key

/-- A change of variables between two minimal models has `v(u) = 1`, for `Δ(W) ≠ 0`. -/
private theorem val_u_inv_eq_one (W : WeierstrassCurve K) [W.IsMinimal R]
    (C : VariableChange K) [(C • W).IsMinimal R] (hΔ : W.Δ ≠ 0) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u⁻¹ : K) = 1 := by
  have h1 := val_Δ_smul_le (R := R) W C inferInstance
  have h2 := val_Δ_smul_le (R := R) (C • W) C⁻¹ (by rw [inv_smul_smul]; infer_instance)
  rw [inv_smul_smul] at h2
  have heq := le_antisymm h1 h2
  rw [variableChange_Δ, map_mul, map_pow] at heq
  have hd : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hΔ
  have ha : valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u⁻¹ : K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
  obtain ⟨A, hA⟩ : ∃ A : ℤ,
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u⁻¹ : K) = WithZero.exp A :=
    ⟨_, (WithZero.exp_log ha).symm⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ,
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = WithZero.exp D :=
    ⟨_, (WithZero.exp_log hd).symm⟩
  rw [hA, hD, ← WithZero.exp_nsmul, ← WithZero.exp_add] at heq
  rw [hA, ← WithZero.exp_zero]
  have := WithZero.exp_injective heq
  simp only [nsmul_eq_mul] at this
  push_cast at this
  congr 1
  omega

/-- Good reduction passes from a minimal model to another one. -/
private theorem hasGoodReduction_smul (W : WeierstrassCurve K) [W.IsMinimal R]
    (C : VariableChange K) [hC : (C • W).IsMinimal R] (hW : W.HasGoodReduction R) :
    (C • W).HasGoodReduction R := by
  have hΔ : W.Δ ≠ 0 := fun h => by
    have := hW.goodReduction
    rw [h, map_zero] at this
    exact zero_ne_one this
  refine { toIsMinimal := hC, goodReduction := ?_ }
  rw [variableChange_Δ, map_mul, map_pow, val_u_inv_eq_one (R := R) W C hΔ, one_pow, one_mul]
  exact hW.goodReduction

/-- Two minimal models of one curve have good reduction together. -/
private theorem hasGoodReduction_smul_iff (W : WeierstrassCurve K) [W.IsMinimal R]
    (C : VariableChange K) [(C • W).IsMinimal R] :
    (C • W).HasGoodReduction R ↔ W.HasGoodReduction R := by
  refine ⟨fun h => ?_, hasGoodReduction_smul W C⟩
  have := hasGoodReduction_smul (R := R) (C • W) C⁻¹
    (hC := by rw [inv_smul_smul]; infer_instance) h
  rwa [inv_smul_smul] at this

/-- A curve with `Δ = 0` has no minimal model with good reduction. -/
private theorem not_hasGoodReduction_minimal_of_Δ_eq_zero {W : WeierstrassCurve K}
    (hΔ : W.Δ = 0) : ¬ (W.minimal R).HasGoodReduction R := fun h => by
  have h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      ((W.exists_isMinimal R).choose • W).Δ = 1 := h.goodReduction
  rw [variableChange_Δ, hΔ, mul_zero, map_zero] at h1
  exact zero_ne_one h1

/-- Minimality through ratios of discriminants, for `Δ(W) ≠ 0`: `W` is minimal exactly when it is
integral and `Δ(C • W) / Δ(W)` is integral for every integral `C • W`. -/
private theorem isMinimal_iff_ratio (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    W.IsMinimal R ↔ W.IsIntegral R ∧ ∀ C : VariableChange K, (C • W).IsIntegral R →
      (C • W).Δ / W.Δ ∈ Set.range (algebraMap R K) := by
  have hpos : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hΔ)
  constructor
  · intro hW
    refine ⟨inferInstance, fun C hC => ?_⟩
    rw [← val_le_one_iff_mem_range, map_div₀, div_le_one₀ hpos]
    exact val_Δ_smul_le W C hC
  · rintro ⟨hW, h⟩
    have h1 : ((1 : VariableChange K) • W).IsIntegral R := by rwa [one_smul]
    refine ⟨⟨h1, fun C hC _ => ?_⟩⟩
    rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral (hW := hC),
      valuation_Δ_aux_eq_of_isIntegral (hW := h1), one_smul, ← div_le_one₀ hpos, ← map_div₀,
      val_le_one_iff_mem_range]
    exact h C hC

variable {R' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
  {K' : Type*} [Field K'] [Algebra R' K'] [IsFractionRing R' K']

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [IsDomain R']
  [IsDiscreteValuationRing R'] [IsFractionRing R' K'] in
/-- Integrality passes along an isomorphism of fraction fields that matches the integers. -/
private theorem isIntegral_map_iff (φ : K ≃+* K')
    (hφ : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ φ x ∈ Set.range (algebraMap R' K'))
    (W : WeierstrassCurve K) : (W.map (φ : K →+* K')).IsIntegral R' ↔ W.IsIntegral R := by
  rw [isIntegral_iff_mem_range, isIntegral_iff_mem_range]
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, RingEquiv.coe_toRingHom, ← hφ]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [IsDomain R']
  [IsDiscreteValuationRing R'] [IsFractionRing R' K'] in
/-- Every change of variables over `K'` comes from one over `K`. -/
private theorem exists_variableChange_map (φ : K ≃+* K') (C' : VariableChange K') :
    ∃ C : VariableChange K, C.map (φ : K →+* K') = C' :=
  ⟨C'.map (φ.symm : K' →+* K), by
    rw [VariableChange.map_map, RingEquiv.comp_symm, VariableChange.map_id]⟩

/-- Minimality passes along an isomorphism of fraction fields that matches the integers, for
`Δ(W) ≠ 0`. -/
private theorem isMinimal_map_iff (φ : K ≃+* K')
    (hφ : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ φ x ∈ Set.range (algebraMap R' K'))
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    (W.map (φ : K →+* K')).IsMinimal R' ↔ W.IsMinimal R := by
  have hΔ' : (W.map (φ : K →+* K')).Δ ≠ 0 := by
    rw [map_Δ]
    exact (map_ne_zero _).mpr hΔ
  rw [isMinimal_iff_ratio _ hΔ', isMinimal_iff_ratio _ hΔ, isIntegral_map_iff φ hφ]
  refine and_congr_right fun _ => ⟨fun h C hC => ?_, fun h C' hC' => ?_⟩
  · have h' := h (C.map (φ : K →+* K'))
      (by rw [map_variableChange, isIntegral_map_iff φ hφ]; exact hC)
    rwa [map_variableChange, map_Δ, map_Δ, ← map_div₀, RingEquiv.coe_toRingHom, ← hφ] at h'
  · obtain ⟨C, rfl⟩ := exists_variableChange_map φ C'
    rw [map_variableChange, isIntegral_map_iff φ hφ] at hC'
    rw [map_variableChange, map_Δ, map_Δ, ← map_div₀, RingEquiv.coe_toRingHom, ← hφ]
    exact h C hC'

/-- Good reduction passes along an isomorphism of fraction fields that matches the integers, for
`Δ(W) ≠ 0`. -/
private theorem hasGoodReduction_map_iff (φ : K ≃+* K')
    (hφ : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ φ x ∈ Set.range (algebraMap R' K'))
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    (W.map (φ : K →+* K')).HasGoodReduction R' ↔ W.HasGoodReduction R := by
  have hΔ' : φ W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  rw [hasGoodReduction_iff, hasGoodReduction_iff, isMinimal_map_iff φ hφ W hΔ, map_Δ,
    RingEquiv.coe_toRingHom, val_eq_one_iff_mem_range hΔ', val_eq_one_iff_mem_range hΔ,
    ← map_inv₀, ← hφ, ← hφ]

/-- The chosen minimal models of `W` and of its transport along an isomorphism of fraction fields
that matches the integers have good reduction together. -/
private theorem hasGoodReduction_minimal_map_iff (φ : K ≃+* K')
    (hφ : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ φ x ∈ Set.range (algebraMap R' K'))
    (W : WeierstrassCurve K) :
    ((W.map (φ : K →+* K')).minimal R').HasGoodReduction R' ↔
      (W.minimal R).HasGoodReduction R := by
  by_cases hΔ : W.Δ = 0
  · have hΔ' : (W.map (φ : K →+* K')).Δ = 0 := by rw [map_Δ, hΔ, map_zero]
    exact iff_of_false (not_hasGoodReduction_minimal_of_Δ_eq_zero hΔ')
      (not_hasGoodReduction_minimal_of_Δ_eq_zero hΔ)
  set C := (W.exists_isMinimal R).choose
  have hM : (W.minimal R).Δ ≠ 0 := by
    change (C • W).Δ ≠ 0
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  have hMmin : ((W.minimal R).map (φ : K →+* K')).IsMinimal R' :=
    (isMinimal_map_iff φ hφ _ hM).mpr inferInstance
  obtain ⟨D, hD⟩ : ∃ D : VariableChange K', (W.minimal R).map (φ : K →+* K') =
      D • (W.map (φ : K →+* K')).minimal R' := by
    refine ⟨C.map (φ : K →+* K') * ((W.map (φ : K →+* K')).exists_isMinimal R').choose⁻¹, ?_⟩
    change (C • W).map (φ : K →+* K') =
      _ • ((W.map (φ : K →+* K')).exists_isMinimal R').choose • W.map (φ : K →+* K')
    rw [smul_smul, inv_mul_cancel_right, map_variableChange]
  have : (D • (W.map (φ : K →+* K')).minimal R').IsMinimal R' := hD ▸ hMmin
  rw [← hasGoodReduction_smul_iff ((W.map (φ : K →+* K')).minimal R') D, ← hD,
    hasGoodReduction_map_iff φ hφ _ hM]

end Transport

/-! ### The places of `ℚ` -/

/-- The rational prime below a finite place `v` of `ℚ`. -/
private abbrev primeOf (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv v : ℕ)

private theorem primeOf_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (primeOf v).Prime :=
  (Rat.HeightOneSpectrum.primesEquiv v).2

private theorem primeOf_injective : Function.Injective primeOf :=
  fun _ _ h => Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

/-- The residue field of the completion of `ℚ` at `v` has `p_v` elements. -/
private theorem natCard_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = primeOf v := by
  have : Fact (primeOf v).Prime := ⟨primeOf_prime v⟩
  set e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv,
    Nat.card_congr (PadicInt.residueField (p := primeOf v)).toEquiv, Nat.card_zmod]

/-- Mathlib's isomorphism `ℚ_[p_v] ≃ ℚ_v` maps `ℤ_[p_v]` exactly onto the integers of `ℚ_v`. -/
private theorem padicEquiv_symm_mem_range_iff (v : HeightOneSpectrum (𝓞 ℚ))
    [Fact (primeOf v).Prime] (x : ℚ_[primeOf v]) :
    x ∈ Set.range (algebraMap ℤ_[primeOf v] ℚ_[primeOf v]) ↔
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm x ∈
        Set.range (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) := by
  have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  have hL : x ∈ Set.range (algebraMap ℤ_[primeOf v] ℚ_[primeOf v]) ↔
      x ∈ PadicInt.subring (primeOf v) := by
    rw [PadicInt.mem_subring_iff]
    constructor
    · rintro ⟨r, rfl⟩
      exact r.norm_le_one
    · intro h
      exact ⟨⟨x, h⟩, rfl⟩
  have hR : ∀ y : v.adicCompletion ℚ,
      y ∈ Set.range (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) ↔
        y ∈ v.adicCompletionIntegers ℚ := by
    intro y
    constructor
    · rintro ⟨r, rfl⟩
      exact r.2
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
  rw [hL, hR]
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hb.surjOn hx
    rw [← hyx, ContinuousAlgEquiv.symm_apply_apply]
    exact hy
  · intro hx
    have := hb.mapsTo hx
    rwa [ContinuousAlgEquiv.apply_symm_apply] at this

/-- The base change of `E` to `ℚ_v` is the transport of its base change to `ℚ_[p_v]`. -/
private theorem map_padicEquiv_baseChange (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) [Fact (primeOf v).Prime] :
    (E.baseChange ℚ_[primeOf v]).map
      ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toAlgEquiv.toRingEquiv :
        ℚ_[primeOf v] →+* v.adicCompletion ℚ) = E.baseChange (v.adicCompletion ℚ) := by
  rw [baseChange, baseChange, map_map]
  congr 1
  exact RingHom.ext_rat _ _

/-- The chosen minimal models of `E` over the integers of `ℚ_v` and over `ℤ_[p_v]` have good
reduction together. -/
private theorem hasGoodReduction_minimal_adicCompletion_iff (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) [Fact (primeOf v).Prime] :
    ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
        (v.adicCompletionIntegers ℚ) ↔
      ((E.baseChange ℚ_[primeOf v]).minimal ℤ_[primeOf v]).HasGoodReduction ℤ_[primeOf v] := by
  rw [← map_padicEquiv_baseChange E v]
  exact hasGoodReduction_minimal_map_iff _ (padicEquiv_symm_mem_range_iff v) _

/-! ### The Euler factors of the L-function -/

/-- The residue fields of the completions of a number field are finite of prime-power size. -/
private theorem isPrimePow_natCard_residueField {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsPrimePow (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
      Nat.card (𝓞 K ⧸ v.asIdeal) :=
    Nat.card_congr (v.completionResidueFieldEquiv (K := K)).toEquiv
  rw [hcard]
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card _

/-- **The L-function of a Weierstrass curve over a number field is multiplicative.** For a
number field `K` and a Weierstrass curve `W` over `K` (no hypothesis on the equation), the
coefficients `W.LFunction n` of the L-function form a multiplicative arithmetic function:
`W.LFunction 1 = 1` and `W.LFunction (m * n) = W.LFunction m * W.LFunction n` for coprime `m`
and `n`.

Source: J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §4, p. 194 and
Proposition 4.5, p. 198, for `K = ℚ`. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) : W.LFunction.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_eulerProduct _ fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      (isPrimePow_natCard_residueField v) _ (constantCoeff_localPowerSeries _)

/-- The coefficient of the L-function of `E/ℚ` at a power of the prime below the place `v` is the
corresponding coefficient of the local power series at `v`. -/
private theorem LFunction_apply_primeOf_pow (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    E.LFunction (primeOf v ^ k) = PowerSeries.coeff k
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  classical
  set q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun w => Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) with hqdef
  have hqv : ∀ w, q w = primeOf w := natCard_residueField_adicCompletionIntegers
  have hN : Northcott q := by
    constructor
    intro b
    have hset : {w | q w ≤ b} =
        Rat.HeightOneSpectrum.primesEquiv ⁻¹' {p : Nat.Primes | (p : ℕ) ≤ b} := by
      ext w
      simp [hqv]
    rw [hset]
    refine Set.Finite.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn) ?_
    exact (Set.finite_le_nat b).preimage (Subtype.val_injective.injOn)
  obtain ⟨s, hs, hs'⟩ := ((ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q
    (fun w => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun w => constantCoeff_localPowerSeries _) (primeOf v ^ k)).and
    (Filter.eventually_ge_atTop {v})).exists
  rw [show E.LFunction = ArithmeticFunction.eulerProduct (fun w =>
      ArithmeticFunction.ofPowerSeries (q w)
        ((E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ)))
      from rfl, ← hs,
    prod_ofPowerSeries_apply_prime_pow q (fun w => (hqv w) ▸ primeOf_prime w)
      (fun w w' h => primeOf_injective (by rw [← hqv, ← hqv]; exact h))
      _ (fun w => constantCoeff_localPowerSeries _) (primeOf_prime v) v (hqv v) s k,
    ite_eq_left (hs' (Finset.mem_singleton_self _))]

open Classical in
/-- The prime-power recursion of the coefficients of `E.LFunction` at a prime `p`, with the
indicator of good reduction of the chosen minimal model over `ℤ_[p]`. -/
private theorem LFunction_apply_prime_pow_add_two (E : WeierstrassCurve ℚ) (p : ℕ)
    [hp : Fact p.Prime] (r : ℕ) :
    E.LFunction (p ^ (r + 2)) = E.LFunction p * E.LFunction (p ^ (r + 1)) -
      (if ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] then (p : ℤ) else 0) *
        E.LFunction (p ^ r) := by
  obtain ⟨v, rfl⟩ : ∃ v, primeOf v = p :=
    ⟨Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp.out⟩,
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp.out⟩)⟩
  have hgood := hasGoodReduction_minimal_adicCompletion_iff E v
  rw [show E.LFunction (primeOf v) = E.LFunction (primeOf v ^ 1) by rw [pow_one],
    LFunction_apply_primeOf_pow, LFunction_apply_primeOf_pow, LFunction_apply_primeOf_pow,
    LFunction_apply_primeOf_pow, localPowerSeries,
    coeff_invOfUnit_add_two _ (coeff_localPolynomial_zero _)
      (fun n hn => coeff_localPolynomial_eq_zero _ hn), coeff_localPolynomial_two,
    natCard_residueField_adicCompletionIntegers]
  by_cases hg : ((E.baseChange ℚ_[primeOf v]).minimal ℤ_[primeOf v]).HasGoodReduction
      ℤ_[primeOf v]
  · rw [ite_eq_left (hgood.mpr hg), ite_eq_left hg]
  · rw [ite_eq_right (fun h => hg (hgood.mp h)), ite_eq_right hg]

/-- **Hecke recursion for the L-function of a Weierstrass curve over ℚ at a prime of good
reduction.** Let `E` be a Weierstrass curve over `ℚ` (no hypothesis on the equation) and `p` a
prime (`Fact p.Prime`) such that the chosen minimal model of `E` over `ℤ_[p]`,
`(E.baseChange ℚ_[p]).minimal ℤ_[p]`, has good reduction. Then for every `r : ℕ` the coefficients
of the L-function satisfy
`E.LFunction (p ^ (r + 2)) = E.LFunction p * E.LFunction (p ^ (r + 1)) - p * E.LFunction (p ^ r)`.

Source: J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §4, p. 194 and
Proposition 4.5, p. 198. -/
theorem LFunction_apply_prime_pow_add_two_of_hasGoodReduction (E : WeierstrassCurve ℚ) (p : ℕ)
    [Fact p.Prime] (h : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) (r : ℕ) :
    E.LFunction (p ^ (r + 2)) =
      E.LFunction p * E.LFunction (p ^ (r + 1)) - p * E.LFunction (p ^ r) := by
  classical
  rw [LFunction_apply_prime_pow_add_two, ite_eq_left h]

/-- **Prime-power coefficients of the L-function of a Weierstrass curve over ℚ at a prime of bad
reduction.** Let `E` be a Weierstrass curve over `ℚ` (no hypothesis on the equation) and `p` a
prime (`Fact p.Prime`) such that the chosen minimal model of `E` over `ℤ_[p]`,
`(E.baseChange ℚ_[p]).minimal ℤ_[p]`, does not have good reduction. Then for every `r : ℕ`,
`E.LFunction (p ^ r) = E.LFunction p ^ r`.

Source: J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §4, p. 194 and
Proposition 4.5, p. 198. -/
theorem LFunction_apply_prime_pow_of_not_hasGoodReduction (E : WeierstrassCurve ℚ) (p : ℕ)
    [Fact p.Prime] (h : ¬ ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p])
    (r : ℕ) : E.LFunction (p ^ r) = E.LFunction p ^ r := by
  classical
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, ih with
    | 0, _ => rw [pow_zero, pow_zero, (isMultiplicative_LFunction E).map_one]
    | 1, _ => rw [pow_one, pow_one]
    | r + 2, ih =>
      rw [LFunction_apply_prime_pow_add_two, ite_eq_right h, zero_mul, sub_zero,
        ih (r + 1) (by omega), pow_succ' (E.LFunction p) (r + 1)]

end WeierstrassCurve
