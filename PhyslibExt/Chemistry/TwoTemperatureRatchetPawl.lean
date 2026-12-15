/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import PhyslibExt.Chemistry.Thermodynamics.Entropy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balance and stall load of the two-temperature ratchet and pawl

The two-rate model: stepping rates, heat/work bookkeeping, balance and the stall Carnot ratio.

## i. Overview

`WantedExt.Physics.twoTemperatureRatchetPawl_balance_stall` gives the two rates,
forward and backward heat/work bookkeeping, balance at equal temperatures and zero load, and
backward stepping at equal temperatures under positive load, the positive-rate load threshold,
and the stall work and Carnot ratio.
Its hypotheses are positive real attempt frequency, barrier energy, step angle, bath temperatures
and Boltzmann constant,
and nonnegative real load. The stall conclusions assume the second bath is colder.
The nonnegative-load hypothesis follows the source; the conclusions do not need it.
The ratio concerns per-step bookkeeping; conduction through the coupling is outside the model.

## ii. Main results

- `WantedExt.Physics.twoTemperatureRatchetPawl_balance_stall`: rate decomposition,
  both bookkeeping directions, balance at equal temperatures and zero load and backward stepping
  at equal temperatures under positive load, the positive-rate threshold, and the stall identities
  when the second bath is colder.

## iii. Table of contents

- The private helper `WantedExt.Physics.rate_pos_iff` compares exponential arguments and clears
  positive denominators to establish the load threshold.
- `WantedExt.Physics.twoTemperatureRatchetPawl_balance_stall` proves balance and stall identities.

## iv. References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 46-1 to 46-4,
https://www.feynmanlectures.caltech.edu/I_46.html; J. M. R. Parrondo and P. Español,
“Criticism of Feynman's analysis of the ratchet as an engine”, *American Journal of Physics*
64 (1996), 1125–1130, https://doi.org/10.1119/1.18393.
-/

public section

namespace WantedExt.Physics

private lemma rate_pos_iff (ν ε θ T₁ T₂ kB ℓ : ℝ) (hν : 0 < ν)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hkB : 0 < kB) :
    0 < ν * (Real.exp (-(ε + ℓ * θ) / (kB * T₁)) - Real.exp (-ε / (kB * T₂))) ↔
      ℓ * θ < ε * (T₁ / T₂ - 1) := by
  rw [mul_pos_iff_of_pos_left hν, sub_pos, Real.exp_lt_exp,
    div_lt_div_iff₀ (mul_pos hkB hT₂) (mul_pos hkB hT₁)]
  have hcancel : -ε * (kB * T₁) < -(ε + ℓ * θ) * (kB * T₂) ↔
      (ε + ℓ * θ) * T₂ < ε * T₁ := by
    calc
      _ ↔ kB * ((ε + ℓ * θ) * T₂) < kB * (ε * T₁) := by
        constructor <;> intro h <;> nlinarith only [h]
      _ ↔ _ := mul_lt_mul_iff_right₀ hkB
  rw [hcancel, div_sub_one hT₂.ne', ← mul_div_assoc, lt_div_iff₀ hT₂]
  constructor <;> intro h <;> nlinarith only [h]

set_option linter.unusedVariables false in
/-- In the two-rate ratchet and pawl model, let `ν, ε, θ, T₁, T₂, kB > 0` be real,
with symbolic Boltzmann constant `kB`, and let the real load torque satisfy `L ≥ 0`.
At load `ℓ`, the forward rate is `ν * exp (-(ε + ℓ * θ) / (kB * T₁))`, the backward
rate is `ν * exp (-ε / (kB * T₂))`, and the net forward rate is their difference
`R ℓ = ν * (exp (-(ε + ℓ * θ) / (kB * T₁)) - exp (-ε / (kB * T₂)))`.
The bookkeeping triple is (heat drawn from bath 1, work on the load, heat given to bath 2):
a forward step has `(ε + ℓ * θ, ℓ * θ, ε)` and a backward step has its negative.

At equal temperatures, `R L = 0` for zero load and `R L < 0` for positive load.
In general, `R L > 0` iff `L * θ < ε * (T₁ / T₂ - 1)`.
For `T₂ < T₁`, the stall torque `Lstar = ε * (T₁ - T₂) / (T₂ * θ)` satisfies
`Lstar * θ = ε * (T₁ - T₂) / T₂` and `R Lstar = 0`. Its per-step work/heat ratio
`Lstar * θ / (ε + Lstar * θ)` equals `1 - T₂ / T₁`, that is,
`Chemistry.Thermodynamics.carnotEfficiency T₂ T₁`. This is the model's per-step ratio;
heat conduction through the mechanical coupling is outside the model.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 46-1 to 46-4,
https://www.feynmanlectures.caltech.edu/I_46.html; J. M. R. Parrondo and P. Español,
“Criticism of Feynman's analysis of the ratchet as an engine”, *American Journal of Physics*
64 (1996), 1125–1130, https://doi.org/10.1119/1.18393. -/
public theorem twoTemperatureRatchetPawl_balance_stall
    (ν ε θ T₁ T₂ kB L : ℝ) (hν : 0 < ν) (hε : 0 < ε) (hθ : 0 < θ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hkB : 0 < kB) (hL : 0 ≤ L) :
    let forwardRate : ℝ → ℝ := fun ℓ => ν * Real.exp (-(ε + ℓ * θ) / (kB * T₁))
    let backwardRate : ℝ := ν * Real.exp (-ε / (kB * T₂))
    let R : ℝ → ℝ := fun ℓ =>
      ν * (Real.exp (-(ε + ℓ * θ) / (kB * T₁)) - Real.exp (-ε / (kB * T₂)))
    let step : Bool → ℝ → ℝ × ℝ × ℝ := fun forward ℓ =>
      if forward then (ε + ℓ * θ, ℓ * θ, ε) else (-(ε + ℓ * θ), -(ℓ * θ), -ε)
    let Lstar : ℝ := ε * (T₁ - T₂) / (T₂ * θ)
    R L = forwardRate L - backwardRate ∧
    step true L = (ε + L * θ, L * θ, ε) ∧
    step false L = (-(ε + L * θ), -(L * θ), -ε) ∧
    (T₁ = T₂ → L = 0 → R L = 0) ∧
    (T₁ = T₂ → 0 < L → R L < 0) ∧
    (0 < R L ↔ L * θ < ε * (T₁ / T₂ - 1)) ∧
    (T₂ < T₁ →
      Lstar * θ = ε * (T₁ - T₂) / T₂ ∧ R Lstar = 0 ∧
      Lstar * θ / (ε + Lstar * θ) = 1 - T₂ / T₁ ∧
      Lstar * θ / (ε + Lstar * θ) = Chemistry.Thermodynamics.carnotEfficiency T₂ T₁)
    := by
  dsimp only
  refine ⟨mul_sub _ _ _, rfl, rfl, ?_, ?_,
    rate_pos_iff ν ε θ T₁ T₂ kB L hν hT₁ hT₂ hkB, ?_⟩
  · intro hT hzero
    simp [hT, hzero]
  · intro hT hpositive
    apply mul_neg_of_pos_of_neg hν
    apply sub_neg.mpr
    apply Real.exp_lt_exp.mpr
    rw [hT, div_lt_div_iff_of_pos_right (mul_pos hkB hT₂)]
    linarith [mul_pos hpositive hθ]
  · intro _
    have hwork : ε * (T₁ - T₂) / (T₂ * θ) * θ = ε * (T₁ - T₂) / T₂ := by
      field_simp [hT₂.ne', hθ.ne']
    have hheat : ε + ε * (T₁ - T₂) / T₂ = ε * T₁ / T₂ := by
      field_simp [hT₂.ne']
      ring
    have hargument : -(ε + ε * (T₁ - T₂) / T₂) / (kB * T₁) =
        -ε / (kB * T₂) := by
      rw [hheat]
      field_simp [hkB.ne', hT₁.ne', hT₂.ne']
    have hratio : ε * (T₁ - T₂) / T₂ / (ε + ε * (T₁ - T₂) / T₂) =
        1 - T₂ / T₁ := by
      rw [hheat]
      field_simp [hε.ne', hT₁.ne', hT₂.ne']
    refine ⟨hwork, ?_, ?_, ?_⟩
    · rw [hwork, hargument, sub_self, mul_zero]
    · rw [hwork]
      exact hratio
    · rw [hwork]
      exact hratio

end WantedExt.Physics
