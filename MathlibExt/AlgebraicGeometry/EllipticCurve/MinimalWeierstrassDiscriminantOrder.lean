/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-!
# A discriminant of order less than twelve gives a minimal equation

Let `R` be a discrete valuation ring with fraction field `K`. An integral Weierstrass equation
over `K` whose discriminant has order less than `12` at the maximal ideal of `R` is minimal
(`WeierstrassCurve.isMinimal_of_exp_neg_twelve_lt_valuation_Δ`).
-/

@[expose] public section

namespace WeierstrassCurve

open IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing WithZero

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **An integral Weierstrass equation whose discriminant has order less than `12` is minimal.**
Let `R` be a discrete valuation ring with fraction field `K`, and let `W` be a Weierstrass curve
over `K` that is integral over `R`. If the valuation of its discriminant at the maximal ideal of
`R` exceeds `exp (-12)`, that is, if `ord(Δ_W) < 12` (the valuation is multiplicative,
`v = exp (-ord)`), then `W` is minimal (`WeierstrassCurve.IsMinimal`): no change of variables `C`
with `C • W` integral gives `C • W` a discriminant of larger valuation, that is, of smaller order.
Derived here from the transformation law `Δ(C • W) = u⁻¹² Δ_W`: an integral `C • W` with
`ord(u) > 0` would have `ord(Δ(C • W)) = ord(Δ_W) - 12 ord(u) < 0`. -/
theorem isMinimal_of_exp_neg_twelve_lt_valuation_Δ {W : WeierstrassCurve K}
    [hW : IsIntegral R W] (hΔ : exp (-12 : ℤ) < valuation K (maximalIdeal R) W.Δ) :
    IsMinimal R W := by
  refine ⟨⟨by simpa using hW, fun C hC _ ↦ ?_⟩⟩
  have : IsIntegral R (C • W) := hC
  simp only [one_smul]
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R W,
    valuation_Δ_aux_eq_of_isIntegral R (C • W)]
  have h1 : valuation K (maximalIdeal R) (C • W).Δ ≤ 1 := by
    simpa [valuation_Δ_aux_eq_of_isIntegral R (C • W)] using (valuation_Δ_aux R (C • W)).2
  rw [variableChange_Δ, map_mul, map_pow] at h1 ⊢
  set a := valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)
  rcases le_or_gt a 1 with ha | ha
  · calc a ^ 12 * valuation K (maximalIdeal R) W.Δ
        ≤ 1 * valuation K (maximalIdeal R) W.Δ := by gcongr; exact pow_le_one' ha 12
      _ = valuation K (maximalIdeal R) W.Δ := one_mul _
  · exfalso
    have ha0 : a ≠ 0 := (zero_lt_one.trans ha).ne'
    have hexp : exp (1 : ℤ) ≤ a := by
      have hlog : (0 : ℤ) < a.log := by
        rw [← log_one (M := ℤ)]
        exact (log_lt_log one_ne_zero ha0).mpr ha
      rw [← exp_log ha0, exp_le_exp]
      omega
    have h12 : exp (12 : ℤ) ≤ a ^ 12 := by
      calc exp (12 : ℤ) = exp (1 : ℤ) ^ 12 := by rw [← exp_nsmul]; rfl
        _ ≤ a ^ 12 := pow_le_pow_left₀ zero_le hexp 12
    have hlt : 1 < a ^ 12 * valuation K (maximalIdeal R) W.Δ :=
      calc (1 : ℤᵐ⁰) = exp (12 : ℤ) * exp (-12 : ℤ) := by rw [← exp_add]; rfl
        _ < a ^ 12 * valuation K (maximalIdeal R) W.Δ :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h12 hΔ zero_le
            (lt_of_lt_of_le (by simp) h12)
    exact (not_le.mpr hlt) h1

end WeierstrassCurve
