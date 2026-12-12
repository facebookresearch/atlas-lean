/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Stabilization of the age-dependent SIR model by the state-feedback vaccination law

Sonveaux and Winkin close the age-dependent SIR model of
`Domains.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination` with their state-feedback
vaccination law. In the coordinates `Ī = I` and `S̄` of their (27) the closed loop is a linear
transport system whose boundary term at age `0` carries a Dirac mass `δ₀`; replacing `δ₀` by a
term `dₖ` of a Dirac sequence on `[0, L]`, a bounded perturbation, gives the approximated model
of their (37), for which their Theorem 5, through their Lemma 5, gives the exponential
convergence of the infected population to zero in `L¹(0, L)`.

`exponential_decay_of_infected` states that conclusion under the conditions on the design
parameters of their (39)–(43), and `tunedGains_exponential_decay_of_infected` under the tuning
functions of their (45) and (46), the stability half of their Theorem 6. The positivity half of
that theorem is
`Domains.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination.Model.vaccinationLaw_nonneg`.

## Conventions and hypotheses beyond those printed in the source

* The `L¹(0, L)` norm of an age profile `u` is written `∫₀ᴸ |u(a)| da`, and the decay is stated
  with constants `M` and `ω` that do not depend on the initial profiles or on the horizon `T`;
  the source states the conclusion of its Theorem 5 as `‖Ik(t, ·)‖₁ → 0 as t → ∞` and gets the
  exponential rate from the growth bound of its Lemma 5.
* The source writes `sup_{a ∈ [0, L]}` in the conditions (41) and (42) on `c₁` and `c₂`; the
  statements ask those suprema to exist.
* The source's `κ` is a bounded `C¹` solution of its Riccati equation with `κ(a) ≤ K` on
  `[0, L]`, whose existence it takes from Bounit and Hammouri; the statements take such a `κ` as
  a hypothesis.
* The source assumes a positive constant birth inflow `B` and a positive transmission rate `β`.

## Not stated here

The source's Remark 2 only conjectures the same convergence for the original model, whose
boundary term carries the Dirac mass `δ₀`, so no statement here asserts it. The threshold
`R(0)` of the source's Corollary 1, for a vaccination rate that does not depend on time, is a
result about the limiting normalized model of its Section 3 and is not stated here either.

## References

* C. Sonveaux and J. J. Winkin, *State feedback control law design for an age-dependent SIR
  model*, arXiv:2205.08140, doi:10.48550/arXiv.2205.08140, Section 5 (Lemmas 3–5, Theorems 4–6);
  published version: Automatica 158 (2023) 111297, doi:10.1016/j.automatica.2023.111297.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeDependentSIRFeedbackVaccinationWanted

open MeasureTheory Set
open Domains.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination

/-- **Exponential decay of the infected population in the approximated closed loop** (Sonveaux
and Winkin 2022, Theorem 5, through their Lemma 5). Let the maximum age `L` and the birth inflow
`B` be positive, let the transmission rate `β` be positive and differentiable at every age of
`[0, L]`, let `(γ + μ) / β` be differentiable there, and let `d` be a term of a Dirac sequence on
`[0, L]`. Let `K > 0` and let `κ` be differentiable on `[0, L]` with continuous derivative there,
with `κ(a) ≤ K` and

`κ'(a) + κ(a)² - H(a) κ(a) + G(a) = 0`   for `a ∈ [0, L]`,

where `G = -α̃₁ + g` and `H = -α̃₂ + h` are the coefficients of the closed loop. Let the design
constants `c₁` and `c₂` satisfy the source's (41)–(43):

`1 < c₁`,  `sup_{[0, L]} (α̃₁ - g) < c₁`,  `β(0) B / K < c₁`,
`0 < c₂`,  `β(0) B (1 + K c₁) / (1 + β(0) B) - K < c₂`,  `sup_{[0, L]} (α̃₂ - h) < c₂`,
`c₂ ≤ K (c₁ - 1)`,

the two suprema being over `[0, L]` and assumed to exist. Then there are `M > 0` and `ω > 0`
such that for every horizon `T`, all initial profiles `Ī₀` and `S̄₀` integrable on `[0, L]` and
every solution `(Ī, S̄)` of the approximated closed-loop system with those profiles,

`∫₀ᴸ |Ī(t, a)| da ≤ M exp (-ω t) (∫₀ᴸ |Ī₀(a)| da + ∫₀ᴸ |S̄₀(a)| da)`   for `t ∈ [0, T]`.

Source: C. Sonveaux and J. J. Winkin, *State feedback control law design for an age-dependent
SIR model*, arXiv:2205.08140, Section 5, Lemma 5 and Theorem 5. -/
public theorem_wanted exponential_decay_of_infected (m : Model) (α₁ α₂ κ d : ℝ → ℝ) (K c₁ c₂ : ℝ)
    (hL : 0 < m.maxAge) (hB : 0 < m.birth)
    (hβ : ∀ a ∈ Icc 0 m.maxAge, 0 < m.transmission a)
    (hβd : ∀ a ∈ Icc 0 m.maxAge, DifferentiableAt ℝ m.transmission a)
    (hratio : ∀ a ∈ Icc 0 m.maxAge,
      DifferentiableAt ℝ (fun x => (m.recovery x + m.mortality x) / m.transmission x) a)
    (hd : m.IsDiracSequenceTerm d)
    (hK : 0 < K) (hκd : ∀ a ∈ Icc 0 m.maxAge, DifferentiableAt ℝ κ a)
    (hκc : ContinuousOn (deriv κ) (Icc 0 m.maxAge)) (hκK : ∀ a ∈ Icc 0 m.maxAge, κ a ≤ K)
    (hκ : ∀ a ∈ Icc 0 m.maxAge,
      deriv κ a + κ a ^ 2 - m.closedLoopH α₂ a * κ a + m.closedLoopG α₁ a = 0)
    (hbdd₁ : BddAbove ((fun a => α₁ a - m.removalDrift a) '' Icc 0 m.maxAge))
    (hbdd₂ : BddAbove ((fun a => α₂ a - m.transmissionLogDeriv a) '' Icc 0 m.maxAge))
    (hc₁ : 1 < c₁)
    (hc₁g : sSup ((fun a => α₁ a - m.removalDrift a) '' Icc 0 m.maxAge) < c₁)
    (hc₁B : m.transmission 0 * m.birth / K < c₁)
    (hc₂ : 0 < c₂)
    (hc₂B : m.transmission 0 * m.birth * (1 + K * c₁) / (1 + m.transmission 0 * m.birth) - K < c₂)
    (hc₂h : sSup ((fun a => α₂ a - m.transmissionLogDeriv a) '' Icc 0 m.maxAge) < c₂)
    (hc : c₂ ≤ K * (c₁ - 1)) :
    ∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧
      ∀ (T : ℝ) (Ibar₀ Sbar₀ : ℝ → ℝ) (Ibar Sbar : ℝ → ℝ → ℝ),
        IntervalIntegrable Ibar₀ volume 0 m.maxAge →
        IntervalIntegrable Sbar₀ volume 0 m.maxAge →
        m.IsApproxClosedLoopSolution α₁ α₂ d T Ibar₀ Sbar₀ Ibar Sbar →
        ∀ t ∈ Icc 0 T, ∫ a in (0 : ℝ)..m.maxAge, |Ibar t a| ≤
          M * Real.exp (-ω * t) * ((∫ a in (0 : ℝ)..m.maxAge, |Ibar₀ a|) +
            ∫ a in (0 : ℝ)..m.maxAge, |Sbar₀ a|)

/-- **The tuned state feedback drives the infected population to zero exponentially** (Sonveaux
and Winkin 2022, Theorem 6, stability half). Let the maximum age `L` and the birth inflow `B` be
positive, let the transmission rate `β` be positive and differentiable at every age of `[0, L]`,
let `(γ + μ) / β` be differentiable there, and let `d` be a term of a Dirac sequence on `[0, L]`.
Take the tuning functions `α̃₂(a) = 3 ν + 2 Γ + β(a) N` and
`α̃₁(a) = -(μ(a) + γ(a)) (μ(a) + γ(a) - α̃₂(a))` of the source's (45) and (46), and assume that
`α̃₁ - g` and `α̃₂ - h` are bounded above on `[0, L]`. Let `K > 0` and let `κ` be differentiable
on `[0, L]` with continuous derivative there, with `κ(a) ≤ K` and
`κ'(a) + κ(a)² - H(a) κ(a) + G(a) = 0` on `[0, L]` for the closed-loop coefficients `G` and `H`
of those tuning functions. Then there are `M > 0` and `ω > 0` such that for every horizon `T`,
all initial profiles `Ī₀` and `S̄₀` integrable on `[0, L]` and every solution `(Ī, S̄)` of the
approximated closed-loop system with those profiles,

`∫₀ᴸ |Ī(t, a)| da ≤ M exp (-ω t) (∫₀ᴸ |Ī₀(a)| da + ∫₀ᴸ |S̄₀(a)| da)`   for `t ∈ [0, T]`.

Source: C. Sonveaux and J. J. Winkin, *State feedback control law design for an age-dependent
SIR model*, arXiv:2205.08140, Section 5, Theorem 5 and Theorem 6. -/
public theorem_wanted tunedGains_exponential_decay_of_infected (m : Model) (ν Γ N : ℝ)
    (κ d : ℝ → ℝ) (K : ℝ)
    (hL : 0 < m.maxAge) (hB : 0 < m.birth)
    (hβ : ∀ a ∈ Icc 0 m.maxAge, 0 < m.transmission a)
    (hβd : ∀ a ∈ Icc 0 m.maxAge, DifferentiableAt ℝ m.transmission a)
    (hratio : ∀ a ∈ Icc 0 m.maxAge,
      DifferentiableAt ℝ (fun x => (m.recovery x + m.mortality x) / m.transmission x) a)
    (hd : m.IsDiracSequenceTerm d)
    (hbdd₁ : BddAbove ((fun a => m.tunedGain₁ ν Γ N a - m.removalDrift a) '' Icc 0 m.maxAge))
    (hbdd₂ : BddAbove
      ((fun a => m.tunedGain₂ ν Γ N a - m.transmissionLogDeriv a) '' Icc 0 m.maxAge))
    (hK : 0 < K) (hκd : ∀ a ∈ Icc 0 m.maxAge, DifferentiableAt ℝ κ a)
    (hκc : ContinuousOn (deriv κ) (Icc 0 m.maxAge)) (hκK : ∀ a ∈ Icc 0 m.maxAge, κ a ≤ K)
    (hκ : ∀ a ∈ Icc 0 m.maxAge, deriv κ a + κ a ^ 2 -
      m.closedLoopH (m.tunedGain₂ ν Γ N) a * κ a + m.closedLoopG (m.tunedGain₁ ν Γ N) a = 0) :
    ∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧
      ∀ (T : ℝ) (Ibar₀ Sbar₀ : ℝ → ℝ) (Ibar Sbar : ℝ → ℝ → ℝ),
        IntervalIntegrable Ibar₀ volume 0 m.maxAge →
        IntervalIntegrable Sbar₀ volume 0 m.maxAge →
        m.IsApproxClosedLoopSolution (m.tunedGain₁ ν Γ N) (m.tunedGain₂ ν Γ N) d T Ibar₀ Sbar₀
          Ibar Sbar →
        ∀ t ∈ Icc 0 T, ∫ a in (0 : ℝ)..m.maxAge, |Ibar t a| ≤
          M * Real.exp (-ω * t) * ((∫ a in (0 : ℝ)..m.maxAge, |Ibar₀ a|) +
            ∫ a in (0 : ℝ)..m.maxAge, |Sbar₀ a|)

end WantedExt.Biology.Epidemiology.AgeDependentSIRFeedbackVaccinationWanted
