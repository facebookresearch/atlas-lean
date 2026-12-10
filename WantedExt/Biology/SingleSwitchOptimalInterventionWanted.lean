/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRAsymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.SingleSwitchOptimalInterventionWanted

open Set MeasureTheory
open scoped Topology

/-- A control $\sigma$ is admissible when it is measurable, $0 \le \sigma(t) \le \sigma_0$ for every
$t \in [0, T]$, and $\sigma(t) = \sigma_0$ for $t > T$. -/
def AdmissibleControl (σ₀ T : ℝ) (σ : ℝ → ℝ) : Prop :=
  Measurable σ ∧ (∀ t ∈ Icc 0 T, σ t ∈ Icc 0 σ₀) ∧ ∀ t, T < t → σ t = σ₀

/-- The controlled SIR equations in integral form: on $[0, T]$, $x$ and $y$ are continuous,
$t \mapsto \gamma \sigma(t) x(t) y(t)$ is integrable, $0 < x(t)$, $0 < y(t)$ and
$x(t) + y(t) \le 1$, and $x(t) = x_0 - \int_0^t \gamma \sigma x y \, ds$ and
$y(t) = y_0 + \int_0^t (\gamma \sigma x y - \gamma y) \, ds$. The removed fraction is
`1 - x - y`. -/
structure IsControlledSolution (γ T x₀ y₀ : ℝ) (σ x y : ℝ → ℝ) : Prop where
  continuous_susceptible : ContinuousOn x (Icc 0 T)
  continuous_infected : ContinuousOn y (Icc 0 T)
  incidence_integrable : IntervalIntegrable (fun t => γ * σ t * x t * y t) volume 0 T
  feasible : ∀ t ∈ Icc 0 T, 0 < x t ∧ 0 < y t ∧ x t + y t ≤ 1
  susceptible_eq : ∀ t ∈ Icc 0 T,
    x t = x₀ - ∫ s in 0..t, γ * σ s * x s * y s
  infected_eq : ∀ t ∈ Icc 0 T,
    y t = y₀ + ∫ s in 0..t, γ * σ s * x s * y s - γ * y s

/-- The eventual susceptible fraction of the uncontrolled continuation from `(x, y)`.
It is the susceptible limit supplied by `IsSolution.tendsto_final_size` for a normalized
SIR solution with transmission rate `γ * σ₀` and initial removed fraction `1 - x - y`.
The value outside the nonnegative epidemiological parameter domain is set to zero. -/
noncomputable def finalSusceptibles (γ σ₀ x y : ℝ) : ℝ := by
  classical
  by_cases h : 0 < γ ∧ 0 < σ₀ ∧ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1
  · obtain ⟨hγ, hσ₀, hx, hy, hxy⟩ := h
    let e := MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg
      (β := γ * σ₀) (N := 1) hγ.le hx hy (sub_nonneg.mpr hxy)
    have hd := e.choose_spec.choose_spec.choose_spec
    exact (hd.1.tendsto_final_size (mul_nonneg hγ.le hσ₀.le) hγ (by norm_num)
      (by simpa only [hd.2.1] using hx)
      (by simpa only [hd.2.2.1] using hy)
      (by simpa only [hd.2.2.2.1] using sub_nonneg.mpr hxy)).choose
  · exact 0

/-- The single-switch control: $\sigma_0$ for $t < \tau$, $0$ for $\tau \le t \le T$, and
$\sigma_0$ for $t > T$. -/
noncomputable def singleSwitch (σ₀ T τ t : ℝ) : ℝ :=
  if t < τ ∨ T < t then σ₀ else 0

/-- Let $\gamma > 0$ (recovery rate), $\sigma_0 > 0$ (basic reproduction number) and $T > 0$, and
start the normalized SIR model from susceptible and infected fractions $x_0 > 0$, $y_0 > 0$ with
$x_0 + y_0 \le 1$; $x_u$ is the susceptible fraction of the uncontrolled solution (reproduction
number $\sigma_0$) from that state. There is a $\tau \in [0, T)$ such that the single-switch control
$\sigma^*$ ($\sigma_0$ for $t < \tau$, $0$ for $\tau \le t \le T$, $\sigma_0$ for $t > T$) is
admissible and has a controlled solution, and for every admissible control $\sigma$ (measurable,
$0 \le \sigma(t) \le \sigma_0$ on $[0, T]$, $\sigma(t) = \sigma_0$ for $t > T$) with a controlled
solution (integral form, no running cost), the final susceptible fraction of the uncontrolled
continuation from the state at time $T$ is at most that of $\sigma^*$, with equality if and only if
$\sigma = \sigma^*$ almost everywhere on $[0, T]$. If $x_0 \le 1 / (\sigma_0 (1 - e^{-\gamma T}))$,
then $\tau = 0$; otherwise $\tau \in (0, T)$ is the unique $s \in (0, T)$ with
$x_u(s) = 1 / (\sigma_0 (1 - e^{-\gamma (T - s)}))$.

Source: D. I. Ketcheson, "Optimal control of an SIR epidemic through finite-time
non-pharmaceutical intervention", Journal of Mathematical Biology 83 (2021), 7,
Sections 2–3, Theorems 1–3, https://doi.org/10.1007/s00285-021-01628-9. -/
theorem_wanted exists_unique_singleSwitch_optimal
    (γ σ₀ T x₀ y₀ : ℝ) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hpopulation : x₀ + y₀ ≤ 1)
    (xu yu ru : ℝ → ℝ)
    (huncontrolled : MathlibExt.Biology.Epidemiology.SIR.IsSolution (γ * σ₀) γ 1 xu yu ru)
    (hxu : xu 0 = x₀) (hyu : yu 0 = y₀) (hru : ru 0 = 1 - x₀ - y₀) :
    ∃ τ ∈ Ico 0 T,
      AdmissibleControl σ₀ T (singleSwitch σ₀ T τ) ∧
      (∃ x y : ℝ → ℝ, IsControlledSolution γ T x₀ y₀ (singleSwitch σ₀ T τ) x y ∧
        ∀ (σ x' y' : ℝ → ℝ), AdmissibleControl σ₀ T σ →
          IsControlledSolution γ T x₀ y₀ σ x' y' →
          finalSusceptibles γ σ₀ (x' T) (y' T) ≤ finalSusceptibles γ σ₀ (x T) (y T) ∧
          (finalSusceptibles γ σ₀ (x' T) (y' T) = finalSusceptibles γ σ₀ (x T) (y T) ↔
            σ =ᵐ[volume.restrict (Icc 0 T)] singleSwitch σ₀ T τ)) ∧
      (x₀ ≤ 1 / (σ₀ * (1 - Real.exp (-γ * T))) → τ = 0) ∧
      (1 / (σ₀ * (1 - Real.exp (-γ * T))) < x₀ →
        τ ∈ Ioo 0 T ∧ xu τ = 1 / (σ₀ * (1 - Real.exp (-γ * (T - τ)))) ∧
        ∀ s ∈ Ioo 0 T, xu s = 1 / (σ₀ * (1 - Real.exp (-γ * (T - s)))) → s = τ)

end WantedExt.Biology.SingleSwitchOptimalInterventionWanted
