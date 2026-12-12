/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Decadic absorbance -/

@[expose] public section

namespace WantedExt.Chemistry.DecadicAbsorbanceWanted

/-- **Decadic absorbance.** For internal absorptance `αᵢ` with `0 ≤ αᵢ < 1`,
request the dimensionless readout (SI unit 1) `A₁₀ = -Real.logb 10 (1 - αᵢ)`.
Its defining type also sets the napierian readout `Aₑ = -Real.log (1 - αᵢ)`.
Both vanish when there is no absorption. The strict upper bound excludes
complete absorption, which has no finite physical logarithmic readout;
Mathlib's real logarithms are totalized at zero.

Internal absorptance and transmitted power exclude surface and cuvette effects,
including reflection losses, with corrections against a reference cell containing
only solvent where applicable. `P₀` and `Pₜᵣ` are numerical power readings in the same
unit. When scattering and luminescence are neglected, conservation of corrected
power is expressed by `h_balance : P₀ = Pₜᵣ + αᵢ * P₀`. For positive powers this gives
`τᵢ = Pₜᵣ / P₀`, `τᵢ + αᵢ = 1`, `A₁₀ = -Real.logb 10 τᵢ = Real.logb 10 (P₀ / Pₜᵣ)`,
and `Aₑ = -Real.log τᵢ`. The definition applies independently at each wavenumber.

Source: E. R. Cohen et al., *Quantities, Units and Symbols in Physical Chemistry*
(IUPAC Green Book), third edition, RSC Publishing (2007), §2.7, p. 36,
and notes 17–19, pp. 36–37. -/
public noncomputable def decadic_absorbance
    (αᵢ : ℝ) (h_nonneg : 0 ≤ αᵢ) (h_lt_one : αᵢ < 1) :
    { A₁₀ : ℝ //
      let Aₑ := -Real.log (1 - αᵢ)
      A₁₀ = -Real.logb 10 (1 - αᵢ) ∧
      (αᵢ = 0 → A₁₀ = 0 ∧ Aₑ = 0) ∧
      (∀ (P₀ Pₜᵣ : ℝ) (h_incident : 0 < P₀) (h_transmitted : 0 < Pₜᵣ)
          (h_balance : P₀ = Pₜᵣ + αᵢ * P₀),
        let τᵢ := Pₜᵣ / P₀
        τᵢ + αᵢ = 1 ∧
        A₁₀ = -Real.logb 10 τᵢ ∧
        A₁₀ = Real.logb 10 (P₀ / Pₜᵣ) ∧
        Aₑ = -Real.log τᵢ) } := by
  refine ⟨-Real.logb 10 (1 - αᵢ), rfl, fun h ↦ ?_,
    fun P₀ Pₜᵣ h_incident h_transmitted h_balance ↦ ?_⟩
  · subst h
    simp
  · have hτ : Pₜᵣ / P₀ = 1 - αᵢ := by
      field_simp
      linarith
    refine ⟨by rw [hτ]; ring, by rw [hτ], ?_, by rw [hτ]⟩
    rw [← Real.logb_inv, ← hτ, inv_div]

end WantedExt.Chemistry.DecadicAbsorbanceWanted
