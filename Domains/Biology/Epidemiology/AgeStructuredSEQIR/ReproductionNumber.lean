/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSEQIR.Model

/-!
# The basic reproduction number of an age-structured SEQIR model

The theorem of Kumar and Abbas (2020, Section 3) on the age-structured SEQIR model of
`Domains.Biology.Epidemiology.AgeStructuredSEQIR.Model`, in one statement: the steady states and
the endemic ones, the basic reproduction number `R₀ = F(0) = 𝓡₁ + 𝓡₂` as the sum of the direct and
quarantine routes, the derivative of the Lyapunov functional and its bound by
`(R₀ - 1) ∫₀^∞ k₂ i U`, and the closed form of `R₀` for constant mortality and homogeneous mixing.

## Main result

* `basic_reproduction_number`.

## References

* M. Kumar, S. Abbas, *Analysis of steady state solutions to an age structured SEQIR model with
  optimal vaccination*, arXiv:2012.10068 (2020), Sections 2 and 3; Math. Methods Appl. Sci.
  45(17) (2022), 10718–10735.
-/

@[expose] public section

open MeasureTheory Set Filter Real

namespace Domains.Biology.Epidemiology.AgeStructuredSEQIR

variable {p : Rates} {U k₁ k₂ : ℝ → ℝ}

/-- **Steady states, reproduction number and Lyapunov bound of the age-structured SEQIR model**
(Kumar and Abbas 2020, Section 3, with Section 3.2). Let the rates `μ₁, q₁, γ₁, γ₂, γ` be
nonnegative; let the age density `U` and the mixing factors `k₁, k₂` (contact kernel
`k(a, b) = k₁(a) k₂(b)`) be continuous on `ℝ` (only their values at ages `a ≥ 0` enter) and
nonnegative on `[0, ∞)`; let `k₂ U`, the weight `α₃ = lyapunovWeight₃ p U k₂` and the integrand
`k₂ U î₀` of `R₀ = F(0)` (`î₀ = infectiousProfile p k₁ 0`) be integrable on `(0, ∞)`. Then:

1. Steady states (`IsSteadyState`) are exactly the profiles of the force of infection `H k₁`,
   where `H = ∫₀^∞ k₂ U i`: `s = susceptibleProfile k₁ H`, `e = H ê_H`, `q = H q̂_H`, `i = H î_H` on
   `[0, ∞)`, with `H = 0` or `F(H) = 1` (`F = reproductionFunctional p U k₁ k₂`); for `H = 0` they
   are the disease-free state `s = 1`, `e = q = i = 0` (`susceptibleProfile_zero`). The endemic
   ones, with `i ≥ 0` on `[0, ∞)` and not identically zero there, are the profiles of the levels
   `h > 0` with `F(h) = 1`.
2. `R₀ = F(0) = 𝓡₁ + 𝓡₂` (`directReproduction`, `quarantineReproduction`).
3. Along every solution (`IsSolution`) whose fractions lie in `[0, 1]` at ages `a ≥ 0` and times
   `t > 0`, and whose time derivatives of `e, q, i` are bounded by some `M` at ages and times
   `a, t > 0`, the Lyapunov functional `V = lyapunovFunctional p U k₂ e q i` has, at every
   `t > 0`, the derivative `V̇(t) = (∫₀^∞ α₁ s k₁ da - 1) ∫₀^∞ k₂(b) i(b, t) U(b) db`, with
   `α₁ = lyapunovWeight₁ p U k₂`, and `V̇(t) ≤ (R₀ - 1) ∫₀^∞ k₂(b) i(b, t) U(b) db`.
4. For any constant mortality `μ > 0`, `U(a) = μ e^{-μ a}`, and homogeneous mixing `k₁ ≡ 1`,
   `k₂ ≡ κ`, with any real `κ`: `𝓡₁ = κ μ₁ / ((μ + γ)(μ + μ₁ + q₁))`,
   `𝓡₂ = κ γ₁ q₁ / ((μ + γ)(μ + γ₁ + γ₂)(μ + μ₁ + q₁))`, `R₀ = 𝓡₁ + 𝓡₂`, and without quarantine
   (`q₁ = 0`), `R₀ = κ μ₁ / ((μ + γ)(μ + μ₁))`.

The weight in the bound of item 3 is `k₂`, as the source's Eqs. (3.20)–(3.21) give; its
Eqs. (3.22) and (3.30) print `k₁` there.

Source: M. Kumar, S. Abbas, *Analysis of steady state solutions to an age structured SEQIR model
with optimal vaccination*, arXiv:2012.10068 (2020), Eqs. (2.3), (3.1)–(3.30) and Section 3.2;
Math. Methods Appl. Sci. 45(17) (2022), 10718–10735. -/
theorem basic_reproduction_number (hμ₁ : 0 ≤ p.μ₁) (hq₁ : 0 ≤ p.q₁) (hγ₁ : 0 ≤ p.γ₁)
    (hγ₂ : 0 ≤ p.γ₂) (hγ : 0 ≤ p.γ) (hk₁ : Continuous k₁) (hk₂ : Continuous k₂)
    (hU : Continuous U) (hk₁0 : ∀ a, 0 ≤ a → 0 ≤ k₁ a) (hk₂0 : ∀ a, 0 ≤ a → 0 ≤ k₂ a)
    (hU0 : ∀ a, 0 ≤ a → 0 ≤ U a) (hk₂U : IntegrableOn (fun x => k₂ x * U x) (Ioi 0))
    (hα₃ : IntegrableOn (lyapunovWeight₃ p U k₂) (Ioi 0))
    (hR₀ : IntegrableOn (fun b => k₂ b * U b * infectiousProfile p k₁ 0 b) (Ioi 0)) :
    (∀ (s e q i : ℝ → ℝ) (H : ℝ), H = ∫ σ in Ioi 0, k₂ σ * U σ * i σ →
      (IsSteadyState p U k₁ k₂ s e q i ↔
        ((H = 0 ∨ reproductionFunctional p U k₁ k₂ H = 1) ∧
          ∀ a, 0 ≤ a → s a = susceptibleProfile k₁ H a ∧ e a = H * exposedProfile p k₁ H a ∧
            q a = H * quarantinedProfile p k₁ H a ∧ i a = H * infectiousProfile p k₁ H a))) ∧
    (∀ s e q i : ℝ → ℝ,
      (IsSteadyState p U k₁ k₂ s e q i ∧ (∀ a, 0 ≤ a → 0 ≤ i a) ∧ ∃ a, 0 ≤ a ∧ i a ≠ 0) ↔
        ∃ h, 0 < h ∧ reproductionFunctional p U k₁ k₂ h = 1 ∧
          ∀ a, 0 ≤ a → s a = susceptibleProfile k₁ h a ∧ e a = h * exposedProfile p k₁ h a ∧
            q a = h * quarantinedProfile p k₁ h a ∧ i a = h * infectiousProfile p k₁ h a) ∧
    reproductionFunctional p U k₁ k₂ 0 =
      directReproduction p U k₁ k₂ + quarantineReproduction p U k₁ k₂ ∧
    (∀ (s e q i : ℝ → ℝ → ℝ) (M : ℝ), IsSolution p U k₁ k₂ s e q i →
      (∀ a t, 0 ≤ a → 0 < t → 0 ≤ s a t ∧ s a t ≤ 1 ∧ 0 ≤ e a t ∧ e a t ≤ 1 ∧
        0 ≤ q a t ∧ q a t ≤ 1 ∧ 0 ≤ i a t ∧ i a t ≤ 1) →
      (∀ a t, 0 < a → 0 < t → |deriv (e a) t| ≤ M ∧ |deriv (q a) t| ≤ M ∧ |deriv (i a) t| ≤ M) →
      ∀ t, 0 < t →
        HasDerivAt (lyapunovFunctional p U k₂ e q i)
          (((∫ a in Ioi 0, lyapunovWeight₁ p U k₂ a * s a t * k₁ a) - 1) *
            ∫ b in Ioi 0, k₂ b * i b t * U b) t ∧
        ((∫ a in Ioi 0, lyapunovWeight₁ p U k₂ a * s a t * k₁ a) - 1) *
            (∫ b in Ioi 0, k₂ b * i b t * U b) ≤
          (reproductionFunctional p U k₁ k₂ 0 - 1) * ∫ b in Ioi 0, k₂ b * i b t * U b) ∧
    (∀ μ : ℝ, 0 < μ → ∀ κ : ℝ,
      directReproduction p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) =
        κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁ + p.q₁)) ∧
      quarantineReproduction p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) =
        κ * p.γ₁ * p.q₁ / ((μ + p.γ) * (μ + p.γ₁ + p.γ₂) * (μ + p.μ₁ + p.q₁)) ∧
      reproductionFunctional p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) 0 =
        κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁ + p.q₁)) +
          κ * p.γ₁ * p.q₁ / ((μ + p.γ) * (μ + p.γ₁ + p.γ₂) * (μ + p.μ₁ + p.q₁)) ∧
      (p.q₁ = 0 →
        reproductionFunctional p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) 0 =
          κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁)))) :=
  ⟨fun _ _ _ _ _ hH => isSteadyState_iff hk₁ hH,
    fun _ _ _ _ => isSteadyState_endemic_iff hμ₁ hq₁ hγ₁ hk₁ hk₁0 hk₂0 hU0,
    reproductionFunctional_zero_of_nonneg hμ₁ hq₁ hγ₁ hk₁ hk₂ hU hk₁0 hk₂0 hU0 hR₀,
    fun _ _ _ _ _ sol hfrac hM _ ht => hasDerivAt_lyapunovFunctional hμ₁ hq₁ hγ₁ hγ₂ hγ hk₂ hU
      hk₂0 hU0 hk₂U hα₃ hk₁ hk₁0 hR₀ sol hfrac hM ht,
    fun _ hμ κ => reproduction_of_constant hμ₁ hq₁ hγ₁ hγ₂ hγ hμ κ⟩

end Domains.Biology.Epidemiology.AgeStructuredSEQIR
