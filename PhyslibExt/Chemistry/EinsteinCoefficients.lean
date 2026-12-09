/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Einstein coefficients from detailed balance

Detailed balance between two levels and thermal radiation fixes the Einstein coefficient relations.

## i. Overview

`PhyslibExt.Physics.einstein_coefficients_from_detailed_balance` derives the degeneracy-weighted
Einstein coefficient relation and equilibrium radiation density from positive Boltzmann
populations, detailed balance at every positive temperature, and unbounded high-temperature
density. It also identifies the coefficient ratio when the density satisfies Planck's law.

## ii. Key results

- `PhyslibExt.Physics.einstein_coefficients_from_detailed_balance`

## iii. Table of contents

- A. Einstein coefficients from detailed balance

## iv. References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §42-5,
https://www.feynmanlectures.caltech.edu/I_42.html; R. C. Hilborn, *Einstein coefficients,
cross sections, f values, dipole moments, and all that*, revised (2002), §III, Eqs. (10)–(13),
https://arxiv.org/abs/physics/0202029v1.
-/

public section

namespace PhyslibExt.Physics

/-! ## A. Einstein coefficients from detailed balance -/

/-- Einstein coefficients from detailed balance for two levels of positive finite degeneracies
`g₁`, `g₂` and positive energy gap `ħ * ω`. All physical constants and coefficients are positive;
the coefficients are independent of temperature. The populations `N₁ T`, `N₂ T` are positive.
Their Boltzmann ratio is expressed using `Chemistry.FiniteEnsembles.boltzmannProb` for the
auxiliary two-state energies `0`, `ħ * ω`: its common normalization cancels, and multiplying
the probability ratio by `g₂ / g₁` gives `(g₂ / g₁) * exp (-(ħ * ω) / (kB * T))`.

The isotropic radiation energy density `u T` is per unit angular frequency at `ω`; absorption,
stimulated emission and spontaneous emission are the only transitions, with rates per atom
`B₁₂ * u T`, `B₂₁ * u T` and `A₂₁`. Detailed balance at every positive temperature, and
`u T → ∞` as `T → ∞`, force `g₁ * B₁₂ = g₂ * B₂₁` and the stated equilibrium density.
If that density is Planck's law for a positive speed of light `c`, then
`A₂₁ / B₂₁ = ħ * ω ^ 3 / (π ^ 2 * c ^ 3)`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §42-5,
https://www.feynmanlectures.caltech.edu/I_42.html; R. C. Hilborn, *Einstein coefficients,
cross sections, f values, dipole moments, and all that*, revised (2002), §III, Eqs. (10)–(13),
https://arxiv.org/abs/physics/0202029v1. -/
public theorem einstein_coefficients_from_detailed_balance
    (g₁ g₂ : ℕ) (ħ ω kB A₂₁ B₁₂ B₂₁ : ℝ) (u N₁ N₂ : ℝ → ℝ)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hħ : 0 < ħ) (hω : 0 < ω) (hkB : 0 < kB)
    (hA₂₁ : 0 < A₂₁) (hB₁₂ : 0 < B₁₂) (hB₂₁ : 0 < B₂₁)
    (hu : ∀ T : ℝ, 0 < T → 0 < u T)
    (hN₁ : ∀ T : ℝ, 0 < T → 0 < N₁ T)
    (hN₂ : ∀ T : ℝ, 0 < T → 0 < N₂ T)
    (hBoltzmann : ∀ T : ℝ, 0 < T →
      N₂ T / N₁ T = ((g₂ : ℝ) / (g₁ : ℝ)) *
        (Chemistry.FiniteEnsembles.boltzmannProb
          (Chemistry.FiniteEnsembles.twoLevelEnergy (ħ * ω)) (1 / (kB * T)) 1 /
        Chemistry.FiniteEnsembles.boltzmannProb
          (Chemistry.FiniteEnsembles.twoLevelEnergy (ħ * ω)) (1 / (kB * T)) 0))
    (hBalance : ∀ T : ℝ, 0 < T →
      N₁ T * B₁₂ * u T = N₂ T * (A₂₁ + B₂₁ * u T))
    (hUnbounded : Filter.Tendsto u Filter.atTop Filter.atTop) :
    (g₁ : ℝ) * B₁₂ = (g₂ : ℝ) * B₂₁ ∧
      (∀ T : ℝ, 0 < T →
        u T = (A₂₁ / B₂₁) / (Real.exp (ħ * ω / (kB * T)) - 1)) ∧
      (∀ c : ℝ, 0 < c →
        (∀ T : ℝ, 0 < T →
          u T = (ħ * ω ^ 3 / (Real.pi ^ 2 * c ^ 3)) *
            (1 / (Real.exp (ħ * ω / (kB * T)) - 1))) →
        A₂₁ / B₂₁ = ħ * ω ^ 3 / (Real.pi ^ 2 * c ^ 3))
    := by
  have hg₁R : 0 < (g₁ : ℝ) := Nat.cast_pos.mpr hg₁
  have hg₂R : 0 < (g₂ : ℝ) := Nat.cast_pos.mpr hg₂
  have hRate (T : ℝ) (hT : 0 < T) :
      (g₁ : ℝ) * B₁₂ * Real.exp (ħ * ω / (kB * T)) =
        (g₂ : ℝ) * (A₂₁ / u T + B₂₁) := by
    have hAbsorption : 0 < N₁ T * B₁₂ * u T := by
      rw [hBalance T hT]
      exact mul_pos (hN₂ T hT) (add_pos hA₂₁ (mul_pos hB₂₁ (hu T hT)))
    have huNonzero : u T ≠ 0 :=
      (pos_of_mul_pos_right hAbsorption (mul_pos (hN₁ T hT) hB₁₂).le).ne'
    have hZ := (Chemistry.FiniteEnsembles.partitionFunction_pos
      (Chemistry.FiniteEnsembles.twoLevelEnergy (ħ * ω)) (1 / (kB * T))).ne'
    have hRatio := hBoltzmann T hT
    simp only [Chemistry.FiniteEnsembles.boltzmannProb,
      Chemistry.FiniteEnsembles.twoLevelEnergy_one,
      Chemistry.FiniteEnsembles.twoLevelEnergy_zero, mul_zero, Real.exp_zero,
      div_div_div_cancel_right₀ hZ, div_one] at hRatio
    have hExponent : -(1 / (kB * T)) * (ħ * ω) = -(ħ * ω / (kB * T)) := by ring
    rw [hExponent, Real.exp_neg, ← div_eq_mul_inv] at hRatio
    have hPop := (div_eq_iff (hN₁ T hT).ne').mp hRatio
    have hReduced : B₁₂ * u T =
        ((g₂ : ℝ) / (g₁ : ℝ) / Real.exp (ħ * ω / (kB * T))) *
          (A₂₁ + B₂₁ * u T) := by
      apply mul_left_cancel₀ (hN₁ T hT).ne'
      calc
        N₁ T * (B₁₂ * u T) = N₁ T * B₁₂ * u T := by ring
        _ = N₂ T * (A₂₁ + B₂₁ * u T) := hBalance T hT
        _ = N₁ T * (((g₂ : ℝ) / (g₁ : ℝ) /
            Real.exp (ħ * ω / (kB * T))) * (A₂₁ + B₂₁ * u T)) := by
          rw [hPop]
          ring
    field_simp [hg₁R.ne', (Real.exp_pos (ħ * ω / (kB * T))).ne',
      huNonzero] at hReduced ⊢
    nlinarith only [hReduced]
  have hInverse : Filter.Tendsto (fun T : ℝ => T⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hGap : Filter.Tendsto (fun T : ℝ => ħ * ω / (kB * T))
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
      hInverse.const_mul (ħ * ω / kB)
  have hExp : Filter.Tendsto (fun T : ℝ => Real.exp (ħ * ω / (kB * T)))
      Filter.atTop (nhds 1) := by
    simpa using hGap.rexp
  have hSpontaneous : Filter.Tendsto (fun T : ℝ => A₂₁ / u T)
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hInverse.comp hUnbounded).const_mul A₂₁
  have hLeft : Filter.Tendsto
      (fun T : ℝ => (g₁ : ℝ) * B₁₂ * Real.exp (ħ * ω / (kB * T)))
      Filter.atTop (nhds ((g₁ : ℝ) * B₁₂)) := by
    simpa using hExp.const_mul ((g₁ : ℝ) * B₁₂)
  have hRight : Filter.Tendsto (fun T : ℝ => (g₂ : ℝ) * (A₂₁ / u T + B₂₁))
      Filter.atTop (nhds ((g₂ : ℝ) * B₂₁)) := by
    simpa using (hSpontaneous.add_const B₂₁).const_mul (g₂ : ℝ)
  have hCoefficients : (g₁ : ℝ) * B₁₂ = (g₂ : ℝ) * B₂₁ :=
    tendsto_nhds_unique_of_eventuallyEq hLeft hRight
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun T hT => hRate T hT)
  have hDensity (T : ℝ) (hT : 0 < T) :
      u T = (A₂₁ / B₂₁) / (Real.exp (ħ * ω / (kB * T)) - 1) := by
    have hDen : 0 < Real.exp (ħ * ω / (kB * T)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hħ hω) (mul_pos hkB hT)))
    have hEquation : B₂₁ * Real.exp (ħ * ω / (kB * T)) = A₂₁ / u T + B₂₁ := by
      apply mul_left_cancel₀ hg₂R.ne'
      simpa only [← mul_assoc, ← hCoefficients] using hRate T hT
    field_simp [(hu T hT).ne', hB₂₁.ne', hDen.ne'] at hEquation ⊢
    nlinarith only [hEquation]
  refine ⟨hCoefficients, hDensity, ?_⟩
  intro c hc hPlanck
  have hDen : 0 < Real.exp (ħ * ω / (kB * (1 : ℝ))) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (div_pos (mul_pos hħ hω) (mul_pos hkB zero_lt_one)))
  have hCompare := (hDensity 1 zero_lt_one).symm.trans (hPlanck 1 zero_lt_one)
  rw [← div_eq_mul_one_div] at hCompare
  exact (div_left_inj₀ hDen.ne').mp hCompare

end PhyslibExt.Physics
