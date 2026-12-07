/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace WantedExt.Biology.VentilationPowerStationarityWanted

/-- The mechanical power of breathing, `P(A, T) = A² S₀² T / (2 π² C) · (1 + π² R C / T)`, for
tracheal velocity `u₀(t) = A sin(2πt/T)` with amplitude `A`, period `T`, tracheal area `S₀`, airway
resistance `R` and compliance `C`: elastic power `A² S₀² T / (2 π² C)` with passive expiration plus
viscous power `R A² S₀² / 2`. Noël and Mauroy (2019), Equation (5), define it for positive `A`, `T`,
`S₀`, `R` and `C`. Here every parameter is a real number, and a quotient with zero denominator is
read as `0`, so `P = 0` when `T = 0` or `C = 0`.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model
of the Human Lung", Frontiers in Physiology 10 (2019), 488,
https://doi.org/10.3389/fphys.2019.00488, Section 2.6, Equation (5). -/
noncomputable def ventilationPower (A T S₀ R C : ℝ) : ℝ :=
  A ^ 2 * S₀ ^ 2 * T / (2 * Real.pi ^ 2 * C) * (1 + Real.pi ^ 2 * R * C / T)

/-- The stationarity function `G(T) = A′(T) (1 + T / (π² R C)) + A(T) / (2 π² R C)` for an amplitude
function `A` of the period. Noël and Mauroy (2019), Section 2.6, define `G` for a differentiable
amplitude function and `R, C > 0`. Here `A′(T)` is read as `0` where `A` is not differentiable, and
a quotient with zero denominator as `0`, so `G(T) = A′(T)` when `R C = 0`.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model
of the Human Lung", Frontiers in Physiology 10 (2019), 488,
https://doi.org/10.3389/fphys.2019.00488, Section 2.6. -/
noncomputable def stationarityFunction (A : ℝ → ℝ) (R C T : ℝ) : ℝ :=
  deriv A T * (1 + T / (Real.pi ^ 2 * R * C)) + A T / (2 * Real.pi ^ 2 * R * C)

/-- **Stationarity at fixed oxygen uptake.** For positive tracheal area, resistance and
compliance, and a positive amplitude function differentiable on an open interval of positive
periods, breathing power is the sum of elastic power (with passive expiration) and viscous
power `R * A(T)^2 * S₀^2 / 2`. Its derivative along the amplitude function is
`A(T) * R * S₀^2 * G(T)`, so its critical periods are exactly the zeros of `G`.
Keeping the amplitude function fixed, equal products of resistance and compliance give the
same stationarity function and the same critical periods.

The existence and differentiability of the amplitude function selected by the fixed oxygen
uptake constraint are assumed. This states a stationarity condition; it asserts neither the
existence of a minimizing period nor that a critical period is a minimum.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a
Model of the Human Lung", Frontiers in Physiology 10 (2019), 488, Section 2.6, Equation (5),
https://doi.org/10.3389/fphys.2019.00488. The viscous power is the value in Equation (5). -/
public theorem_wanted ventilationPower_stationarity (A : ℝ → ℝ) (a b S₀ R C : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hS₀ : 0 < S₀) (hR : 0 < R) (hC : 0 < C)
    (hA_pos : ∀ T ∈ Set.Ioo a b, 0 < A T)
    (hA_diff : DifferentiableOn ℝ A (Set.Ioo a b)) :
    ∀ T ∈ Set.Ioo a b,
      (ventilationPower (A T) T S₀ R C =
        (A T) ^ 2 * S₀ ^ 2 * T / (2 * Real.pi ^ 2 * C) +
          R * (A T) ^ 2 * S₀ ^ 2 / 2) ∧
      HasDerivAt (fun t => ventilationPower (A t) t S₀ R C)
        (A T * R * S₀ ^ 2 * stationarityFunction A R C T) T ∧
      (deriv (fun t => ventilationPower (A t) t S₀ R C) T = 0 ↔
        stationarityFunction A R C T = 0) ∧
      (∀ R' C' : ℝ, 0 < R' → 0 < C' → R' * C' = R * C →
        stationarityFunction A R' C' T = stationarityFunction A R C T ∧
          (deriv (fun t => ventilationPower (A t) t S₀ R' C') T = 0 ↔
            deriv (fun t => ventilationPower (A t) t S₀ R C) T = 0))

end WantedExt.Biology.VentilationPowerStationarityWanted
