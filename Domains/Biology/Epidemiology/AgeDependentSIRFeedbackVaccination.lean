/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Positive state-feedback vaccination for the age-dependent SIR model

Sonveaux and Winkin study the age-dependent SIR model on the ages `a ∈ [0, L]`, with the same
units for age and time, in which the densities `S(t, a)`, `I(t, a)` and `R(t, a)` of susceptible,
infected and recovered hosts solve

* `(∂ₜ + ∂ₐ) S = -(Θ(t, a) + μ(a)) S - β(a) S ∫₀ᴸ I(t, b) db`,
* `(∂ₜ + ∂ₐ) I = -(μ(a) + γ(a)) I + β(a) S ∫₀ᴸ I(t, b) db`,
* `(∂ₜ + ∂ₐ) R = Θ(t, a) S + γ(a) I - μ(a) R`,

with the constant birth inflow `S(t, 0) = B`, no inflow `I(t, 0) = R(t, 0) = 0` of infected or
recovered hosts, age-dependent mortality `μ`, recovery rate `γ` and transmission rate `β`, and
the vaccination rate `Θ(t, a)` as the control (their model (1), with aging speed `1`).

`vaccinationLaw` is their nonlinear state-feedback vaccination law (their (26)), obtained as the
continuous-age limit of a feedback for the age-discretized model, with tuning functions `α̃₁` and
`α̃₂`. For the tuning functions of their (45) and (46) (`tunedGain₂`, `tunedGain₁`) the law is
nonnegative (`Model.vaccinationLaw_nonneg`), so that it is a vaccination rate.

In the coordinates `Ī = I` and `S̄ = -(γ + μ) I + β S ∫₀ᴸ I` (`Model.barSusceptible`, their (27))
the closed loop is the linear transport system (their (31))

* `(∂ₜ + ∂ₐ) Ī = S̄`,
* `(∂ₜ + ∂ₐ) S̄ = G(a) Ī + H(a) S̄`,  with  `G = -α̃₁ + g`  and  `H = -α̃₂ + h`,

for the coefficients `g` and `h` of their (32) and (33) (`Model.removalDrift`,
`Model.transmissionLogDeriv`), with `Ī(t, 0) = 0` and a boundary term for `S̄` at age `0` that
carries a Dirac mass `δ₀`. Replacing `δ₀` by a term `dₖ` of a Dirac sequence on `[0, L]`
(`Model.IsDiracSequenceTerm`), a bounded perturbation, gives the approximated closed loop of
their (37) (`Model.IsApproxClosedLoopSolution`), for which the source proves exponential decay of
the infected population.

## Conventions

* Each equation is read along characteristics, in the sense of
  `McKendrickVonFoerster.IsSolution` on `[0, T] × [0, ∞)`, with the rates read and the integrals
  taken on the age interval `[0, L]`, as in
  `Domains.Biology.Epidemiology.TimeSinceImmunizationSIR`.
* The source puts `ν = sup μ`, `Γ = sup γ` and takes `N` to be the total population; the
  statements here use any upper bounds `ν` of `μ` and `Γ` of `γ` on `[0, L]` and any `N` with
  `∫₀ᴸ I(t, b) db ≤ N`, the source's values being the least such.
* The vaccination law divides by `∫₀ᴸ I(t, b) db`, so `Model.vaccinationLaw_nonneg` reads that
  integral as positive; the source switches the law off once prevalence is small.

## Main definitions

* `Model`, `Model.IsSolution`: the parameters `L`, `B`, `μ`, `γ`, `β` and solutions along
  characteristics for a given vaccination rate.
* `Model.vaccinationLaw`, `Model.tunedGain₁`, `Model.tunedGain₂`: the state-feedback law and the
  tuning functions of the source's positivity theorem.
* `Model.barSusceptible`, `Model.removalDrift`, `Model.transmissionLogDeriv`,
  `Model.closedLoopG`, `Model.closedLoopH`, `Model.IsDiracSequenceTerm`,
  `Model.IsApproxClosedLoopSolution`: the linearizing change of variables, the coefficients of
  the closed loop, and its approximation by a term of a Dirac sequence.

## Main results

* `Model.vaccinationLaw_nonneg`: with the tuning functions of the source's (45) and (46), the
  vaccination law is nonnegative at nonnegative states.

## References

* C. Sonveaux and J. J. Winkin, *State feedback control law design for an age-dependent SIR
  model*, arXiv:2205.08140, doi:10.48550/arXiv.2205.08140, Sections 2 and 5; published version:
  Automatica 158 (2023) 111297, doi:10.1016/j.automatica.2023.111297.
-/

@[expose] public section

open MeasureTheory Set

namespace Domains.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination

/-- **Parameters of the age-dependent SIR model with vaccination** (Sonveaux and Winkin 2022,
model (1)): the maximum age `L`, the constant birth inflow `B` of susceptibles at age `0`, the
mortality rate `μ`, the recovery rate `γ` and the transmission rate `β`. -/
structure Model where
  /-- The maximum age `L`. -/
  maxAge : ℝ
  /-- The constant birth inflow `B` of susceptibles at age `0`. -/
  birth : ℝ
  /-- The mortality rate `μ(a)`. -/
  mortality : ℝ → ℝ
  /-- The recovery rate `γ(a)`. -/
  recovery : ℝ → ℝ
  /-- The transmission rate `β(a)`. -/
  transmission : ℝ → ℝ

namespace Model

/-- **Total infected population** `∫₀ᴸ I(t, b) db` at time `t`. -/
noncomputable def totalInfected (m : Model) (I : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ b in (0 : ℝ)..m.maxAge, I t b

/-- **Solution of the age-dependent SIR model with vaccination rate `Θ`** on `[0, T]` (Sonveaux
and Winkin 2022, model (1) with aging speed `1`): `S`, `I` and `R` solve

* `(∂ₜ + ∂ₐ) S = -(Θ(t, a) + μ(a)) S - β(a) S ∫₀ᴸ I(t, b) db`,
* `(∂ₜ + ∂ₐ) I = -(μ(a) + γ(a)) I + β(a) S ∫₀ᴸ I(t, b) db`,
* `(∂ₜ + ∂ₐ) R = Θ(t, a) S + γ(a) I - μ(a) R`

along characteristics (`McKendrickVonFoerster.IsSolution`) on `[0, T] × [0, ∞)`, with initial age
profiles `S₀`, `I₀`, `R₀`, the constant inflow `B` of susceptibles at age `0` and no inflow of
infected or recovered hosts. -/
structure IsSolution (m : Model) (T : ℝ) (Θ : ℝ → ℝ → ℝ) (S₀ I₀ R₀ : ℝ → ℝ)
    (S I R : ℝ → ℝ → ℝ) : Prop where
  /-- The equation of the susceptibles. -/
  susceptible : McKendrickVonFoerster.IsSolution T
    (fun t a => -(Θ t a + m.mortality a) * S t a
      - m.transmission a * S t a * m.totalInfected I t) S₀ (fun _ => m.birth) S
  /-- The equation of the infected. -/
  infected : McKendrickVonFoerster.IsSolution T
    (fun t a => -(m.mortality a + m.recovery a) * I t a
      + m.transmission a * S t a * m.totalInfected I t) I₀ (fun _ => 0) I
  /-- The equation of the recovered. -/
  removed : McKendrickVonFoerster.IsSolution T
    (fun t a => Θ t a * S t a + m.recovery a * I t a - m.mortality a * R t a) R₀ (fun _ => 0) R

/-! ### The state-feedback vaccination law -/

/-- **State-feedback vaccination law** of Sonveaux and Winkin (2022, (26)), with tuning functions
`α̃₁` and `α̃₂`:

`Θ(t, a) = α̃₂(a) + ∫₀ᴸ β(x) S(t, x) dx - 2 μ(a) - γ(a) - β(a) ∫₀ᴸ I(t, b) db`
`  - (∫₀ᴸ (μ(x) + γ(x)) I(t, x) dx) / ∫₀ᴸ I(t, b) db`
`  + I(t, a) (α̃₁(a) + (μ(a) + γ(a)) (μ(a) + γ(a) - α̃₂(a))) / (β(a) S(t, a) ∫₀ᴸ I(t, b) db)`. -/
noncomputable def vaccinationLaw (m : Model) (α₁ α₂ : ℝ → ℝ) (S I : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  α₂ a + (∫ x in (0 : ℝ)..m.maxAge, m.transmission x * S t x) - 2 * m.mortality a - m.recovery a
    - m.transmission a * m.totalInfected I t
    - (∫ x in (0 : ℝ)..m.maxAge, (m.mortality x + m.recovery x) * I t x) / m.totalInfected I t
    + I t a * (α₁ a + (m.mortality a + m.recovery a) * (m.mortality a + m.recovery a - α₂ a)) /
      (m.transmission a * S t a * m.totalInfected I t)

/-- **Tuning function `α̃₂`** of Sonveaux and Winkin (2022, (45)): `α̃₂(a) = 3 ν + 2 Γ + β(a) N`,
for an upper bound `ν` of `μ` and an upper bound `Γ` of `γ` on `[0, L]` and a bound `N` on the
total infected population. -/
def tunedGain₂ (m : Model) (ν Γ N : ℝ) (a : ℝ) : ℝ := 3 * ν + 2 * Γ + m.transmission a * N

/-- **Tuning function `α̃₁`** of Sonveaux and Winkin (2022, (46)):
`α̃₁(a) = -(μ(a) + γ(a)) (μ(a) + γ(a) - α̃₂(a))`. -/
def tunedGain₁ (m : Model) (ν Γ N : ℝ) (a : ℝ) : ℝ :=
  -(m.mortality a + m.recovery a) * (m.mortality a + m.recovery a - m.tunedGain₂ ν Γ N a)

/-- **The tuning functions cancel the last term of the vaccination law**: for `α̃₁` and `α̃₂` of
Sonveaux and Winkin (2022, (45) and (46)),
`α̃₁(a) + (μ(a) + γ(a)) (μ(a) + γ(a) - α̃₂(a)) = 0`. -/
theorem tunedGain₁_add_eq_zero (m : Model) (ν Γ N a : ℝ) :
    m.tunedGain₁ ν Γ N a +
        (m.mortality a + m.recovery a) * (m.mortality a + m.recovery a - m.tunedGain₂ ν Γ N a) =
      0 := by
  rw [tunedGain₁]
  ring

/-- **The tuned vaccination law is nonnegative** (Sonveaux and Winkin 2022, Theorem 6). Let `ν`
and `Γ` bound `μ` and `γ` on `[0, L]`, let `N` bound the total infected population
`∫₀ᴸ I(t, b) db`, which is positive, and let `β`, `S(t, ·)` and `I(t, ·)` be nonnegative on
`[0, L]`, with `β S(t, ·)`, `I(t, ·)` and `(μ + γ) I(t, ·)` integrable there. Then the
vaccination law with the tuning functions of the source's (45) and (46) is nonnegative at every
age `a ∈ [0, L]`. -/
theorem vaccinationLaw_nonneg (m : Model) {ν Γ N : ℝ} {S I : ℝ → ℝ → ℝ} {t a : ℝ}
    (ha : a ∈ Icc 0 m.maxAge)
    (hβ : ∀ x ∈ Icc 0 m.maxAge, 0 ≤ m.transmission x)
    (hS : ∀ x ∈ Icc 0 m.maxAge, 0 ≤ S t x) (hI : ∀ x ∈ Icc 0 m.maxAge, 0 ≤ I t x)
    (hν : ∀ x ∈ Icc 0 m.maxAge, m.mortality x ≤ ν)
    (hΓ : ∀ x ∈ Icc 0 m.maxAge, m.recovery x ≤ Γ)
    (hN : m.totalInfected I t ≤ N) (hpos : 0 < m.totalInfected I t)
    (hI₁ : IntervalIntegrable (I t) volume 0 m.maxAge)
    (hwI : IntervalIntegrable (fun x => (m.mortality x + m.recovery x) * I t x) volume 0
      m.maxAge) :
    0 ≤ m.vaccinationLaw (m.tunedGain₁ ν Γ N) (m.tunedGain₂ ν Γ N) S I t a := by
  have hL : (0 : ℝ) ≤ m.maxAge := ha.1.trans ha.2
  -- the mean removal rate along the infected is at most `ν + Γ`
  have hmean : (∫ x in (0 : ℝ)..m.maxAge, (m.mortality x + m.recovery x) * I t x) /
      m.totalInfected I t ≤ ν + Γ := by
    rw [div_le_iff₀ hpos]
    calc (∫ x in (0 : ℝ)..m.maxAge, (m.mortality x + m.recovery x) * I t x)
        ≤ ∫ x in (0 : ℝ)..m.maxAge, (ν + Γ) * I t x := by
          refine intervalIntegral.integral_mono_on hL hwI (hI₁.const_mul _) fun x hx => ?_
          exact mul_le_mul_of_nonneg_right (add_le_add (hν x hx) (hΓ x hx)) (hI x hx)
      _ = (ν + Γ) * m.totalInfected I t := intervalIntegral.integral_const_mul _ _
  -- the mean force of infection is nonnegative
  have hβS₀ : 0 ≤ ∫ x in (0 : ℝ)..m.maxAge, m.transmission x * S t x :=
    intervalIntegral.integral_nonneg hL fun x hx => mul_nonneg (hβ x hx) (hS x hx)
  -- the tuning functions cancel the last term of the law
  have hlast : I t a * (m.tunedGain₁ ν Γ N a + (m.mortality a + m.recovery a) *
      (m.mortality a + m.recovery a - m.tunedGain₂ ν Γ N a)) /
      (m.transmission a * S t a * m.totalInfected I t) = 0 := by
    rw [m.tunedGain₁_add_eq_zero]
    simp
  have hβa : m.transmission a * m.totalInfected I t ≤ m.transmission a * N :=
    mul_le_mul_of_nonneg_left hN (hβ a ha)
  have htuned : m.tunedGain₂ ν Γ N a = 3 * ν + 2 * Γ + m.transmission a * N := rfl
  have hμa : m.mortality a ≤ ν := hν a ha
  have hγa : m.recovery a ≤ Γ := hΓ a ha
  rw [vaccinationLaw]
  linarith [hlast, hmean, hβS₀, hβa, htuned, hμa, hγa]

/-! ### The linearizing coordinates and the closed loop -/

/-- **Second coordinate of the linearizing change of variables** of Sonveaux and Winkin (2022,
(27)): `S̄(t, a) = -(γ(a) + μ(a)) I(t, a) + β(a) S(t, a) ∫₀ᴸ I(t, b) db`. The first coordinate is
`Ī = I`. -/
noncomputable def barSusceptible (m : Model) (S I : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  -(m.recovery a + m.mortality a) * I t a + m.transmission a * S t a * m.totalInfected I t

/-- **Logarithmic derivative of the transmission rate**, `h(a) = β'(a) / β(a)` (Sonveaux and
Winkin 2022, (33)). -/
noncomputable def transmissionLogDeriv (m : Model) (a : ℝ) : ℝ :=
  deriv m.transmission a / m.transmission a

/-- **Drift of the removal rate relative to the transmission rate**,
`g(a) = -β(a) d/da ((γ(a) + μ(a)) / β(a))` (Sonveaux and Winkin 2022, (32)). -/
noncomputable def removalDrift (m : Model) (a : ℝ) : ℝ :=
  -m.transmission a * deriv (fun x => (m.recovery x + m.mortality x) / m.transmission x) a

/-- **Coefficient of `Ī` in the closed loop**, `G(a) = -α̃₁(a) + g(a)` (Sonveaux and Winkin 2022,
Section 5.1). -/
noncomputable def closedLoopG (m : Model) (α₁ : ℝ → ℝ) (a : ℝ) : ℝ := -α₁ a + m.removalDrift a

/-- **Coefficient of `S̄` in the closed loop**, `H(a) = -α̃₂(a) + h(a)` (Sonveaux and Winkin 2022,
Section 5.1). -/
noncomputable def closedLoopH (m : Model) (α₂ : ℝ → ℝ) (a : ℝ) : ℝ :=
  -α₂ a + m.transmissionLogDeriv a

/-- **Term of a Dirac sequence on `[0, L]`**, in the properties that the source's bound
`‖D̄ₖ‖ ≤ β(0) B` uses: `d` is nonnegative on `[0, L]`, integrable there, and of unit mass
`∫₀ᴸ d(a) da = 1` (Sonveaux and Winkin 2022, Section 5.1). -/
def IsDiracSequenceTerm (m : Model) (d : ℝ → ℝ) : Prop :=
  (∀ a ∈ Icc 0 m.maxAge, 0 ≤ d a) ∧ IntervalIntegrable d volume 0 m.maxAge ∧
    ∫ a in (0 : ℝ)..m.maxAge, d a = 1

/-- **Solution of the approximated closed-loop system** of Sonveaux and Winkin (2022, (37)) on
`[0, T]`: in the coordinates `Ī = I` and `S̄` of their (27), with the Dirac mass `δ₀` of the
boundary term at age `0` replaced by a term `d` of a Dirac sequence,

* `(∂ₜ + ∂ₐ) Ī = S̄`,  `Ī(t, 0) = 0`,
* `(∂ₜ + ∂ₐ) S̄ = G(a) Ī + H(a) S̄ + d(a) β(0) B ∫₀ᴸ Ī(t, b) db`,  `S̄(t, 0) = 0`,

along characteristics (`McKendrickVonFoerster.IsSolution`) on `[0, T] × [0, ∞)`, with initial age
profiles `Ī₀` and `S̄₀`, and with both sections in `L¹(0, L)` at every time of `[0, T]`, the state
space of the source. -/
structure IsApproxClosedLoopSolution (m : Model) (α₁ α₂ d : ℝ → ℝ) (T : ℝ) (Ibar₀ Sbar₀ : ℝ → ℝ)
    (Ibar Sbar : ℝ → ℝ → ℝ) : Prop where
  /-- The equation of the infected. -/
  infected : McKendrickVonFoerster.IsSolution T Sbar Ibar₀ (fun _ => 0) Ibar
  /-- The equation of the second coordinate, with the approximated boundary term. -/
  bar : McKendrickVonFoerster.IsSolution T
    (fun t a => m.closedLoopG α₁ a * Ibar t a + m.closedLoopH α₂ a * Sbar t a
      + d a * (m.transmission 0 * m.birth * m.totalInfected Ibar t)) Sbar₀ (fun _ => 0) Sbar
  /-- The state stays in `L¹(0, L) × L¹(0, L)`. -/
  integrable : ∀ t ∈ Icc 0 T, IntervalIntegrable (Ibar t) volume 0 m.maxAge ∧
    IntervalIntegrable (Sbar t) volume 0 m.maxAge

end Model

end Domains.Biology.Epidemiology.AgeDependentSIRFeedbackVaccination
