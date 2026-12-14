/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat capacity of a two-state unfolding transition

In the two-state unfolding model with a constant heat-capacity change `ΔC_p`,
`twoState_heatCapacity` computes the native-baseline excess heat capacity
`C_p(T) = d/dT (Θ_U(T) ΔH°(T))` and its integral over a temperature window, and specializes both
to `ΔC_p = 0`.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.TwoStateHeatCapacity

open intervalIntegral

/-- **Heat capacity of a two-state unfolding transition.** Let `R > 0` be the gas constant, and
consider the two-state unfolding model with constant heat-capacity change `ΔC_p`, melting
temperature `T_m > 0` and unfolding enthalpy `ΔH₀` at `T_m`, so that, for `T > 0`,
`ΔH°(T) = ΔH₀ + ΔC_p (T - T_m)` and the stability curve is
`ΔG°(T) = ΔH₀ (1 - T / T_m) + ΔC_p (T - T_m - T ln (T / T_m))`. Let
`K_NU(T) = exp (-ΔG°(T) / (R T))`, `Θ_U(T) = K_NU(T) / (1 + K_NU(T))` and let
`C_p(T) = d/dT (Θ_U(T) ΔH°(T))` be the native-baseline excess heat capacity. Then:

1. for every `T > 0`, `dΘ_U / dT = Θ_U (1 - Θ_U) ΔH°(T) / (R T²)` and
   `C_p(T) = ΔH°(T) dΘ_U / dT + Θ_U(T) ΔC_p = Θ_U (1 - Θ_U) ΔH°(T)² / (R T²) + Θ_U(T) ΔC_p`;
   for all `0 < T₁ < T₂`, `∫_{T₁}^{T₂} C_p(T) dT = Θ_U(T₂) ΔH°(T₂) - Θ_U(T₁) ΔH°(T₁)`;
2. if `ΔC_p = 0`, then `C_p(T) = ΔH₀² / (R T²) · Θ_U(T) (1 - Θ_U(T))` for every `T > 0`, and
   `∫_{T₁}^{T₂} C_p(T) dT = ΔH₀ (Θ_U(T₂) - Θ_U(T₁))` for all `0 < T₁ < T₂`.

Sources: J. Seelig and A. Seelig, "Protein unfolding—thermodynamic perspectives and unfolding
models", International Journal of Molecular Sciences 24(6) (2023), 5457,
https://doi.org/10.3390/ijms24065457, Section 2.1, Eqs. (1)–(3), and Section 2.2.1, Eqs. (5),
(11) and (12); P. Masson and S. Lushchekina, "Conformational stability and denaturation processes
of proteins investigated by electrophoresis under extreme conditions", Molecules 27(20) (2022),
6861, https://doi.org/10.3390/molecules27206861, Section 6.1, Eq. (18). -/
theorem twoState_heatCapacity {R ΔH₀ ΔCp Tm : ℝ} (hR : 0 < R) (hTm : 0 < Tm) :
    let ΔH : ℝ → ℝ := fun T => ΔH₀ + ΔCp * (T - Tm)
    let ΔG : ℝ → ℝ := fun T => ΔH₀ * (1 - T / Tm) + ΔCp * (T - Tm - T * Real.log (T / Tm))
    let K : ℝ → ℝ := fun T => Real.exp (-ΔG T / (R * T))
    let Θ : ℝ → ℝ := fun T => K T / (1 + K T)
    let Cp : ℝ → ℝ := deriv (fun T => Θ T * ΔH T)
    ((∀ T : ℝ, 0 < T →
        HasDerivAt Θ (Θ T * (1 - Θ T) * (ΔH T / (R * T ^ 2))) T ∧
        Cp T = ΔH T * (Θ T * (1 - Θ T) * (ΔH T / (R * T ^ 2))) + Θ T * ΔCp ∧
        Cp T = Θ T * (1 - Θ T) * (ΔH T ^ 2 / (R * T ^ 2)) + Θ T * ΔCp) ∧
      ∀ T₁ T₂ : ℝ, 0 < T₁ → T₁ < T₂ →
        ∫ T in T₁..T₂, Cp T = Θ T₂ * ΔH T₂ - Θ T₁ * ΔH T₁) ∧
    (ΔCp = 0 →
      (∀ T : ℝ, 0 < T → Cp T = ΔH₀ ^ 2 / (R * T ^ 2) * Θ T * (1 - Θ T)) ∧
      ∀ T₁ T₂ : ℝ, 0 < T₁ → T₁ < T₂ → ∫ T in T₁..T₂, Cp T = ΔH₀ * (Θ T₂ - Θ T₁)) := by
  intro ΔH ΔG K Θ Cp
  -- The stability curve and the exponent `g T = -ΔG°(T) / (R T)`.
  have hΔG (T : ℝ) (hT : 0 < T) :
      HasDerivAt ΔG (-(ΔH₀ / Tm) - ΔCp * Real.log (T / Tm)) T := by
    have hne : T / Tm ≠ 0 := by positivity
    have h := (((hasDerivAt_const T (1 : ℝ)).sub ((hasDerivAt_id' T).div_const Tm)).const_mul
      ΔH₀).add ((((hasDerivAt_id' T).sub (hasDerivAt_const T Tm)).sub
      ((hasDerivAt_id' T).mul (((hasDerivAt_id' T).div_const Tm).log hne))).const_mul ΔCp)
    convert h using 1
    field_simp
    ring
  have hg (T : ℝ) (hT : 0 < T) :
      HasDerivAt (fun T => -ΔG T / (R * T)) (ΔH T / (R * T ^ 2)) T := by
    have h2 : HasDerivAt (fun T : ℝ => R * T) R T := by
      simpa using (hasDerivAt_id T).const_mul R
    have h := (hΔG T hT).neg.div h2 (by positivity)
    convert h using 1
    simp only [ΔH, ΔG, Pi.neg_apply]
    generalize Real.log (T / Tm) = L
    field_simp
    ring
  have hKpos (T : ℝ) : 0 < K T := Real.exp_pos _
  have hΘd (T : ℝ) (hT : 0 < T) :
      HasDerivAt Θ (Θ T * (1 - Θ T) * (ΔH T / (R * T ^ 2))) T := by
    have hK : HasDerivAt K (K T * (ΔH T / (R * T ^ 2))) T := by
      have := (hg T hT).exp
      simpa [K, mul_comm] using this
    have h1 : (1 + K T) ≠ 0 := by have := hKpos T; positivity
    have h := hK.div (hK.const_add 1) h1
    convert h using 1
    simp only [Θ]
    field_simp
  have hΔHd (T : ℝ) : HasDerivAt ΔH ΔCp T :=
    ((((hasDerivAt_id' T).sub_const Tm).const_mul ΔCp).const_add ΔH₀).congr_deriv (mul_one ΔCp)
  have hprod (T : ℝ) (hT : 0 < T) : HasDerivAt (fun T => Θ T * ΔH T)
      (ΔH T * (Θ T * (1 - Θ T) * (ΔH T / (R * T ^ 2))) + Θ T * ΔCp) T := by
    convert (hΘd T hT).mul (hΔHd T) using 1
    ring
  have hCp (T : ℝ) (hT : 0 < T) :
      Cp T = ΔH T * (Θ T * (1 - Θ T) * (ΔH T / (R * T ^ 2))) + Θ T * ΔCp :=
    (hprod T hT).deriv
  have hCp' (T : ℝ) (hT : 0 < T) :
      Cp T = Θ T * (1 - Θ T) * (ΔH T ^ 2 / (R * T ^ 2)) + Θ T * ΔCp := by
    rw [hCp T hT]
    ring
  -- The window integral, by the fundamental theorem of calculus.
  have hint (T₁ T₂ : ℝ) (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂) :
      ∫ T in T₁..T₂, Cp T = Θ T₂ * ΔH T₂ - Θ T₁ * ΔH T₁ := by
    have hs : ∀ x ∈ Set.uIcc T₁ T₂, 0 < x := by
      intro x hx
      rw [Set.uIcc_of_le h₁₂.le] at hx
      linarith [hx.1]
    have hΘc : ContinuousOn Θ (Set.uIcc T₁ T₂) :=
      fun x hx => (hΘd x (hs x hx)).continuousAt.continuousWithinAt
    have hΔHc : ContinuousOn ΔH (Set.uIcc T₁ T₂) :=
      fun x _ => (hΔHd x).continuousAt.continuousWithinAt
    have hcont : ContinuousOn Cp (Set.uIcc T₁ T₂) := by
      have hc : ContinuousOn (fun T => Θ T * (1 - Θ T) * (ΔH T ^ 2 / (R * T ^ 2)) + Θ T * ΔCp)
          (Set.uIcc T₁ T₂) := by
        refine ((hΘc.mul (continuousOn_const.sub hΘc)).mul ((hΔHc.pow 2).div
          (continuousOn_const.mul (continuousOn_id.pow 2)) ?_)).add (hΘc.mul continuousOn_const)
        intro x hx
        exact mul_ne_zero hR.ne' (pow_ne_zero 2 (hs x hx).ne')
      exact hc.congr fun x hx => hCp' x (hs x hx)
    exact integral_eq_sub_of_hasDerivAt (fun x hx => by
      rw [hCp x (hs x hx)]
      exact hprod x (hs x hx)) (hcont.intervalIntegrable)
  refine ⟨⟨fun T hT => ⟨hΘd T hT, hCp T hT, hCp' T hT⟩, hint⟩, fun h0 => ⟨fun T hT => ?_,
    fun T₁ T₂ h₁ h₁₂ => ?_⟩⟩
  · rw [hCp' T hT]
    simp only [ΔH, h0, zero_mul, add_zero, mul_zero]
    ring
  · rw [hint T₁ T₂ h₁ h₁₂]
    simp only [ΔH, h0, zero_mul, add_zero]
    ring

end Domains.Biology.Biochemistry.TwoStateHeatCapacity
