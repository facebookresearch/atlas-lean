/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.MinimalDiscriminant

/-!
# A discriminant of order less than twelve at a place attains the minimal order

Let `L` be a number field, `W` a Weierstrass curve over `L` with nonzero discriminant and `v` a
finite place of `L`. If `W` is integral at `v` and `ord_v(Δ_W) < 12`, then `ord_v(Δ_W)` is the
order `δ_v(W)` of the minimal discriminant at `v`
(`WeierstrassCurve.valuation_Δ_eq_exp_minimalDiscriminantOrd_of_exp_neg_twelve_lt`).
-/

@[expose] public section

namespace WeierstrassCurve

open IsDedekindDomain NumberField WithZero

variable {L : Type*} [Field L] [NumberField L]

/-- **An equation whose discriminant has order less than `12` at a place attains the minimal
discriminant order there.** Let `L` be a number field, `W` a Weierstrass curve over `L` with
nonzero discriminant (`W.IsElliptic`) and `v` a finite place of `L` (a height-one prime of `𝓞 L`).
If `W` is integral at `v` (`WeierstrassCurve.IsIntegralAt`) and the `v`-adic valuation of its
discriminant exceeds `exp (-12)`, that is, `ord_v(Δ_W) < 12` (the valuation is multiplicative,
`v = exp (-ord_v)`), then `v(Δ_W) = exp (-δ_v(W))`, where `δ_v(W)` is
`WeierstrassCurve.minimalDiscriminantOrd`: `ord_v(Δ_W) = δ_v(W)`. Derived here from the
transformation law `Δ(C • W) = u⁻¹² Δ_W`: an equation `C • W` integral at `v` with
`ord_v(u) > 0` would have `ord_v(Δ(C • W)) = ord_v(Δ_W) - 12 ord_v(u) < 0`, so every equation
integral at `v` has `ord_v(Δ(C • W)) ≥ ord_v(Δ_W)`. -/
theorem valuation_Δ_eq_exp_minimalDiscriminantOrd_of_exp_neg_twelve_lt
    {W : WeierstrassCurve L} [W.IsElliptic] {v : HeightOneSpectrum (𝓞 L)}
    (hW : W.IsIntegralAt v) (hΔ : exp (-12 : ℤ) < v.valuation L W.Δ) :
    v.valuation L W.Δ = exp (-(W.minimalDiscriminantOrd v : ℤ)) := by
  have key : ∀ C : VariableChange L, (C • W).IsIntegralAt v →
      v.valuation L (C • W).Δ ≤ v.valuation L W.Δ := by
    intro C hC
    have h1 := valuation_Δ_le_one_of_isIntegralAt hC
    rw [variableChange_Δ, map_mul, map_pow] at h1 ⊢
    set a := v.valuation L ((C.u⁻¹ : Lˣ) : L)
    rcases le_or_gt a 1 with ha | ha
    · calc a ^ 12 * v.valuation L W.Δ ≤ 1 * v.valuation L W.Δ := by
            gcongr; exact pow_le_one' ha 12
        _ = v.valuation L W.Δ := one_mul _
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
      have hlt : 1 < a ^ 12 * v.valuation L W.Δ :=
        calc (1 : ℤᵐ⁰) = exp (12 : ℤ) * exp (-12 : ℤ) := by rw [← exp_add]; rfl
          _ < a ^ 12 * v.valuation L W.Δ :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h12 hΔ zero_le
              (lt_of_lt_of_le (by simp) h12)
      exact (not_le.mpr hlt) h1
  refine le_antisymm ?_ ?_
  · simpa using W.minimalDiscriminantOrd_le v 1 (by simpa using hW)
  · obtain ⟨C, hC, hCv⟩ := W.exists_minimalDiscriminantOrd v
    rw [← hCv]
    exact key C hC

end WeierstrassCurve
