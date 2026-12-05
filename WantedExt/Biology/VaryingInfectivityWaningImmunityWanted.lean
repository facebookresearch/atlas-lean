/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.GronwallIntegral
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.Cadlag

/-! # Epidemic law of large numbers with varying infectivity and waning immunity -/

@[expose] public section

namespace WantedExt.Biology.VaryingInfectivityWaningImmunityWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators

/-- The infectivity peak over all nonnegative infection ages. Its probabilistic use requires
almost surely bounded profiles, as specified in `HasIntegrableProfiles`. -/
noncomputable def infectivityPeak {E : Type*} (lam : E → ℝ → ℝ) (e : E) : ℝ :=
  sSup (lam e '' Ici 0)

/-- A law of jointly measurable càdlàg profiles with nonnegative infectivity, susceptibility
in `[0,1]`, infectivity ending before susceptibility starts, and an integrable infectivity peak.
The ordered-support condition also covers profiles whose positive support is empty. -/
def HasIntegrableProfiles {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (lam γ : E → ℝ → ℝ) : Prop :=
  Measurable (fun p : E × ℝ => lam p.1 p.2) ∧
  Measurable (fun p : E × ℝ => γ p.1 p.2) ∧
  (∀ᵐ e ∂μ,
    IsCadlag (fun t : ℝ≥0 => lam e t) ∧ IsCadlag (fun t : ℝ≥0 => γ e t) ∧
    (∀ t ≥ 0, 0 ≤ lam e t ∧ γ e t ∈ Icc 0 1) ∧
    (∀ s ≥ 0, ∀ t ≥ 0, 0 < γ e s → 0 < lam e t → t ≤ s) ∧
    BddAbove (lam e '' Ici 0)) ∧
  Integrable (infectivityPeak lam) μ

/-- Population susceptibility and force of infection. `B` counts infections since time zero;
`τ ... 0` is zero and `τ ... i` for `i > 0` is the time of infection `i`, possibly infinity.
The initial profile includes any infection age already present at time zero. -/
noncomputable def populationState {Ω E : Type*} (lam γ : E → ℝ → ℝ)
    (marks : ℕ → ℕ → Ω → E × ℝ)
    (B : (N : ℕ) → Fin N → Ω → ℝ → ℕ)
    (τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞) (N : ℕ) (ω : Ω) (t : ℝ) : ℝ × ℝ :=
  ((∑ k : Fin N, γ (marks k.val (B N k ω t) ω).1
      (t - (τ N k (B N k ω t) ω).toReal)) / N,
   (∑ k : Fin N, lam (marks k.val (B N k ω t) ω).1
      (t - (τ N k (B N k ω t) ω).toReal)) / N)

/-- A nonexplosive epidemic driven by independent exponential thresholds, whose laws and
independence are supplied separately. The next infection occurs when the accumulated hazard
`γ(age) * force` first reaches the current threshold. Infinite infection times mean that no
further infection occurs. The interval condition identifies the current infection and its age. -/
def IsEpidemic {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam γ : E → ℝ → ℝ) (marks : ℕ → ℕ → Ω → E × ℝ)
    (B : (N : ℕ) → Fin N → Ω → ℝ → ℕ)
    (τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ N (k : Fin N), Measurable (fun p : Ω × ℝ => B N k p.1 p.2)) ∧
  (∀ N (k : Fin N) i, Measurable (τ N k i)) ∧
  ∀ N, 0 < N → ∀ᵐ ω ∂P,
    (∀ k : Fin N, τ N k 0 ω = 0 ∧ Monotone (fun i => τ N k i ω)) ∧
    (∀ (k : Fin N) t, 0 ≤ t →
      τ N k (B N k ω t) ω ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t < τ N k (B N k ω t + 1) ω) ∧
    (∀ (k : Fin N) i, τ N k i ω < ⊤ →
      τ N k i ω < τ N k (i + 1) ω) ∧
    (∀ (k : Fin N) i t, τ N k i ω < ⊤ → (τ N k i ω).toReal ≤ t →
      IntervalIntegrable (fun r => γ (marks k.val i ω).1
        (r - (τ N k i ω).toReal) * (populationState lam γ marks B τ N ω r).2)
        volume (τ N k i ω).toReal t ∧
      (ENNReal.ofReal t < τ N k (i + 1) ω ↔
        (∫ r in (τ N k i ω).toReal..t, γ (marks k.val i ω).1
          (r - (τ N k i ω).toReal) * (populationState lam γ marks B τ N ω r).2) <
        (marks k.val i ω).2))

/-- The deterministic Volterra solution on nonnegative times. The two components are
susceptibility and force of infection. Càdlàg regularity and local integrability specify the
solution class; values at negative times have no role in either the equations or uniqueness. -/
def IsVolterraSolution {E : Type*} [MeasurableSpace E] (μ₀ μ : Measure E)
    (lam γ : E → ℝ → ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  IsCadlag (fun t : ℝ≥0 => x t) ∧
  (∀ t ≥ 0, (x t).1 ∈ Icc 0 1 ∧ 0 ≤ (x t).2) ∧
  (∀ T ≥ 0, IntegrableOn (fun t => (x t).2) (Icc 0 T)) ∧
  ∀ t ≥ 0,
    (x t).1 =
      (∫ e, γ e t * Real.exp (-(∫ r in (0 : ℝ)..t, γ e r * (x r).2)) ∂μ₀) +
      ∫ s in (0 : ℝ)..t,
        (∫ e, γ e (t - s) *
          Real.exp (-(∫ r in s..t, γ e (r - s) * (x r).2)) ∂μ) *
        (x s).1 * (x s).2 ∧
    (x t).2 = (∫ e, lam e t ∂μ₀) +
      ∫ s in (0 : ℝ)..t, (∫ e, lam e (t - s) ∂μ) * (x s).1 * (x s).2

/-- **Law of large numbers with integrable peak infectivity.** Independently assign initial
profiles with law `μ₀`, post-infection profiles with law `μ`, and independent rate-one
exponential thresholds. For the nonexplosive reinfection model with individual hazard equal
to current susceptibility times population force of infection, the normalized susceptibility
and force converge jointly in probability, uniformly on every finite time interval, to the
unique nonnegative càdlàg solution of the two Volterra equations in `IsVolterraSolution`.
Both profile laws require only an integrable peak; there is no common deterministic bound.

Joint measurability, probability normalization, nonexplosive infection histories, and the
càdlàg locally integrable solution class make the stochastic model and its integrals explicit.
Initial profiles describe the state at time zero, including infections predating that time.
Taking post-infection susceptibility identically zero and susceptibility identically one for
initially susceptible individuals gives the varying-infectivity SIR specialization.

Source: Raphaël Forien and Étienne Pardoux, "Stochastic epidemic model with varying infectivity
and waning immunity: The law of large numbers with unbounded infectivity", Electronic
Communications in Probability 31 (2026), 1–13, https://doi.org/10.1214/26-ecp833.
Numbering follows arXiv:2606.11845, Section 2, assumptions (2)–(3) and Theorem 1.
The integral uniqueness estimate uses
`MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral`. -/
theorem_wanted epidemic_law_of_large_numbers {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ μ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (lam γ : E → ℝ → ℝ)
    (hinitial : HasIntegrableProfiles μ₀ lam γ)
    (hprofiles : HasIntegrableProfiles μ lam γ)
    (marks : ℕ → ℕ → Ω → E × ℝ)
    (hmarks : ∀ k i, Measurable (marks k i))
    (hindependent : iIndepFun (fun p : ℕ × ℕ => marks p.1 p.2) P)
    (hlaws : ∀ k i, HasLaw (marks k i)
      ((if i = 0 then μ₀ else μ).prod (expMeasure 1)) P)
    (B : (N : ℕ) → Fin N → Ω → ℝ → ℕ)
    (τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞)
    (hepidemic : IsEpidemic P lam γ marks B τ) :
    ∃ x : ℝ → ℝ × ℝ,
      IsVolterraSolution μ₀ μ lam γ x ∧
      (∀ y : ℝ → ℝ × ℝ, IsVolterraSolution μ₀ μ lam γ y →
        ∀ t ≥ 0, y t = x t) ∧
      (∀ T ≥ 0, ∀ ε > 0,
        Tendsto (fun N : ℕ => P {ω | ∃ t ∈ Icc 0 T,
          ε < max (|(populationState lam γ marks B τ N ω t).1 - (x t).1|)
            (|(populationState lam γ marks B τ N ω t).2 - (x t).2|)})
          atTop (𝓝 0))

end WantedExt.Biology.VaryingInfectivityWaningImmunityWanted
