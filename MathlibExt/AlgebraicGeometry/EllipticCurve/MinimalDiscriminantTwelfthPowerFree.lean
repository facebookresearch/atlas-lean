/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.MinimalDiscriminantOrdBelowTwelve

/-!
# Twelfth-power-free discriminants attain the minimal discriminant at every place

Let `W` be a Weierstrass curve over `ℤ` whose discriminant is divisible by no twelfth power of a
prime. Then at every finite place `v` of `ℚ`, the order of the discriminant of `W` is the order
of the minimal discriminant of `W` over `ℚ`
(`WeierstrassCurve.valuation_Δ_eq_exp_minimalDiscriminantOrd_of_forall_prime_pow_twelve_not_dvd`).
-/

@[expose] public section

namespace WeierstrassCurve

open IsDedekindDomain NumberField WithZero

/-- **A Weierstrass equation over `ℤ` whose discriminant has no prime twelfth-power factor
attains the minimal discriminant order at every place of `ℚ`.** Let `W` be a Weierstrass curve
over `ℤ` such that no `p ^ 12`, for `p` a prime of `ℤ`, divides its discriminant `Δ_W` (so
`Δ_W ≠ 0`). Then for every finite place `v` of `ℚ` (a height-one prime of `𝓞 ℚ`), the
`v`-adic valuation of `Δ_W` is `exp (-δ_v)`, where `δ_v` is
`WeierstrassCurve.minimalDiscriminantOrd` of the base change of `W` to `ℚ`: `ord_v(Δ_W) = δ_v`.
Derived here: `W` is integral at every `v`, and `ord_v(Δ_W) < 12` because `𝓞 ℚ ≃ ℤ`, so `v`
corresponds to a prime `p` of `ℤ` with `ord_v(Δ_W) ≥ 12` exactly when `p ^ 12 ∣ Δ_W`; then
`WeierstrassCurve.valuation_Δ_eq_exp_minimalDiscriminantOrd_of_exp_neg_twelve_lt` applies. -/
theorem valuation_Δ_eq_exp_minimalDiscriminantOrd_of_forall_prime_pow_twelve_not_dvd
    {W : WeierstrassCurve ℤ} (h : ∀ p : ℤ, Prime p → ¬ p ^ 12 ∣ W.Δ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ (W.Δ : ℚ) = exp (-((W.baseChange ℚ).minimalDiscriminantOrd v : ℤ)) := by
  have hΔ0 : W.Δ ≠ 0 := fun h0 ↦ h 2 Int.prime_two (by rw [h0]; exact dvd_zero _)
  have hbΔ : (W.baseChange ℚ).Δ = (W.Δ : ℚ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have : (W.baseChange ℚ).IsElliptic :=
    ⟨by rw [hbΔ]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hΔ0)⟩
  have hint : ∀ n : ℤ, v.valuation ℚ (n : ℚ) ≤ 1 := fun n ↦ by
    have h1 := v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)
    exact_mod_cast h1
  have hW : (W.baseChange ℚ).IsIntegralAt v := by
    simp only [IsIntegralAt, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, algebraMap_int_eq, eq_intCast]
    exact ⟨hint _, hint _, hint _, hint _, hint _⟩
  have hlt : exp (-12 : ℤ) < v.valuation ℚ (W.Δ : ℚ) := by
    by_contra hle
    rw [not_lt] at hle
    have hcast : (W.Δ : ℚ) = algebraMap (𝓞 ℚ) ℚ (W.Δ : 𝓞 ℚ) := (map_intCast _ _).symm
    rw [hcast, HeightOneSpectrum.valuation_of_algebraMap] at hle
    have hdvd : v.asIdeal ^ 12 ∣ Ideal.span {(W.Δ : 𝓞 ℚ)} :=
      (v.intValuation_le_pow_iff_dvd _ 12).mp (by exact_mod_cast hle)
    have : IsPrincipalIdealRing (𝓞 ℚ) :=
      IsPrincipalIdealRing.of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)
        Rat.ringOfIntegersEquiv.symm.surjective
    set π := Submodule.IsPrincipal.generator v.asIdeal
    have hπ : Prime π := Submodule.IsPrincipal.prime_generator_of_isPrime v.asIdeal v.ne_bot
    have hspan : v.asIdeal = Ideal.span {π} := (Ideal.span_singleton_generator v.asIdeal).symm
    rw [hspan, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hdvd
    have hp : Prime (Rat.ringOfIntegersEquiv π) :=
      (MulEquiv.prime_iff (Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃* ℤ)).mpr hπ
    refine h _ hp ?_
    have := map_dvd (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) hdvd
    simpa using this
  have := valuation_Δ_eq_exp_minimalDiscriminantOrd_of_exp_neg_twelve_lt hW (by rwa [hbΔ])
  rwa [hbΔ] at this

end WeierstrassCurve
