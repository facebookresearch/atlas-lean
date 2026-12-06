/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Reliability.HazardRate
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Endemic threshold of a reinfection model with waning immunity and recurrent vaccination

Foutel-Rodier, Charpentier and Guérin (arXiv:2306.13633, v3; J. Math. Biol. 90 (2025), 10)
follow individuals that alternate between an infectious state `I` and a partially susceptible
state `S`. On infection an individual draws a random infectiousness curve `λ` on `[0, T_I)`, with
a random infectious period `T_I`; on recovery, and again at each vaccine dose, it draws an
independent random non-decreasing susceptibility curve `σ : [0, ∞) → [0, 1]` of the time since
that event. Susceptible individuals receive doses at the times of a renewal process with
inter-dose times distributed as `T_V`, until they are reinfected, and a susceptible individual of
age `a` is infected at rate `σ(a) Λ`. With hazard rates `μ_I`, `μ_V` of `T_I`, `T_V`, the
stationary solutions of the source's limiting PDE system (5) solve

  `I' = -μ_I I`,   `S' = -μ_V S - Λ E_a[σ(a)] S`,
  `I(0) = Λ ∫₀^∞ E_a[σ(a)] S(a) da`,   `S(0) = ∫₀^∞ μ_I I + ∫₀^∞ μ_V S`,

with `Λ = ∫₀^∞ E[λ(a) | T_I > a] I(a) da` (eq. (7)) and the biased mean susceptibility
`E_a[σ(a)] = E[σ(a) e^{-Λ φ(a)}] / E[e^{-Λ φ(a)}]` (eq. (8)), where `φ(a) = ∫₀^a σ`. The basic
reproduction number is `R₀ = ∫₀^∞ E[λ(a)] da` (eq. (9)), and the source's endemic function and
stationary mean susceptibility are (eqs. (16) and (18))

  `F_e(x) = x E[T_I] + x E[∫₀^{T_V} e^{-x φ(a)} da] / E[1 - e^{-x φ(T_V)}]`,
  `Σ = E[∫₀^{T_V} σ(a) da] / E[T_V]`.

## Conventions

* The laws are separate measures: `infLaw` on infection histories `θ` (carrying `λ_θ` and
  `T_I(θ)`), `suscLaw` on susceptibility histories `ω` (carrying `σ_ω`), and `vacLaw` on `ℝ` (the
  law of `T_V`). Expectations of quantities of `σ` and `T_V` together are integrals against
  `suscLaw.prod vacLaw`: the independence of `σ` and `T_V` is built in.
* Curves are functions on `ℝ`; only their values on `[0, ∞)` are read. `SuscAdmissible` asks
  `σ_ω(a) ∈ [0, 1]` for every `a`, which any curve on `[0, ∞)` satisfies after extension.
* The source assumes that `T_I` and `T_V` have densities; the hypotheses here ask only that their
  laws have no atoms. Hazard integrals `∫₀^∞ μ(a) f(a) da` follow the source's definition (eq. (6))
  `μ(a) da = P(T ∈ [a, a + da]) / P(T ≥ a)` (`hazardIntegral`), and the profiles use the survival
  functions `P(T > a)` in place of `exp(-∫₀^a μ)`, as the source's proof of its Proposition 3
  does.
* Age profiles are densities on `[0, ∞)`; an equilibrium (`IsEquilibrium`) also asks
  `∫₀^∞ I + ∫₀^∞ S = 1`, the normalization of the source.
* With Lean's `x / 0 = 0`, `F_e(x) = x E[T_I]` when `E[1 - e^{-x φ(T_V)}] = 0`, which for `x > 0`
  happens exactly when `Σ = 0`, where the source's quotient has a zero denominator. The converse
  half of Proposition 3 therefore asks `Σ > 0` (a derived hypothesis).

## Main definitions

* `Model`, `SuscAdmissible`, `VacAdmissible`, `Admissible`: the laws and the standing hypotheses.
* `R0`, `cumSusc`, `infSurv`, `vacSurv`, `hazardIntegral`, `recoveryFlux`, `vaccinationFlux`,
  `condMeanInf`, `forceOfInfection`, `biasedSusc`: `R₀`, `φ`, the survival functions of `T_I` and
  `T_V`, hazard integrals, `E[λ(a) | T_I > a]`, `Λ` and `E_a[σ(a)]`.
* `IsEquilibrium`, `IsEndemicEquilibrium`: stationary solutions, and those with `I(0) > 0`.
* `dfeSusceptible`, `endemicFunction`, `endemicInfected`, `endemicSusceptible`,
  `stationarySusc`: the disease-free profile, `F_e`, the endemic profiles and `Σ`.
* `meanCumSusc`, `withVacLaw`, `ConvexOrderLE`: `Φ(t) = ∫₀^t E[σ(a)] da`, a change of the dose
  law, and the convex order.
* `Comonotone`: curves with `φ_{ω'}(b) < φ_ω(a) → σ_{ω'}(b) ≤ σ_ω(a)`.

## Main results

* `isEquilibrium_and_diseaseFree_iff`: the unique disease-free equilibrium
  `S(a) = P(T_V > a) / E[T_V]` (eq. (12)).
* `SuscAdmissible.exp_neg_integral_biasedSusc`: `exp(-x ∫₀^a E_u[σ(u)] du) = E[e^{-x φ(a)}]`.
* `IsEndemicEquilibrium.endemicFunction_eq`, `isEndemicEquilibrium_endemic` (Proposition 3): the
  force of infection `x = I(0) R₀` of an endemic equilibrium is a positive root of `F_e(x) = R₀`
  and determines the equilibrium on `[0, ∞)`; conversely, if `Σ > 0`, each positive root is the
  force of infection of an endemic equilibrium.
* `tendsto_endemicFunction`, `exists_isEndemicEquilibrium`: `F_e(x) → 1 / Σ` as `x ↓ 0` when
  `Σ > 0`, and an endemic equilibrium exists when `R₀ Σ > 1` (Section 3.2).
* `strictMonoOn_endemicFunction`, `exists_isEndemicEquilibrium_iff`,
  `IsEndemicEquilibrium.eqOn_of_comonotone`, `comonotone_of_deterministic`, `comonotone_of_sirs`
  (Proposition 4): for comonotone curves, in particular deterministic or SIRS-type
  `σ(a) = 1_{a ≥ T_R}` ones, `F_e` is strictly increasing on `(0, ∞)`, an endemic equilibrium
  exists if and only if `R₀ Σ > 1`, and it is unique on `[0, ∞)`.
* `stationarySusc_eq_integral_dfe`: `Σ` is the mean susceptibility at the disease-free
  equilibrium.
* `SuscAdmissible.convexOn_meanCumSusc`, `stationarySusc_eq_integral_meanCumSusc`,
  `meanCumSusc_div_le_stationarySusc`, `stationarySusc_dirac`,
  `stationarySusc_le_of_convexOrderLE`, `monotoneOn_stationarySusc_scale` (Section 4.2): `Φ` is
  convex, `Σ = E[Φ(T_V)] / E[T_V]`, `Σ ≥ Φ(m) / m` when `E[T_V] = m > 0`, with equality for
  `T_V ≡ m`, `Σ` is monotone for the convex order, and `Σ` of the law of `m T_V` is non-decreasing
  in `m > 0`.

## Not formalized

The source's Theorem 1 (the large-population limit, from Forien et al.), its Propositions 1 and 2
(well-posedness of the PDE system and its probabilistic representation), and the stability of
the equilibria (studied numerically there) are not formalized. For curves that are not
comonotone the converse of `exists_isEndemicEquilibrium` is open in the source (Section 3.2).

## Implementation notes

Proposition 4 is proved without derivatives: writing `F_e(x) = x E[T_I] + A(x) / B(x)` with
`A(x) = ∫ P(T_V > a) E[e^{-x φ(a)}] da` and `B(x) = ∫ P(T_V > a) E[σ(a) e^{-x φ(a)}] da`
(eq. (19)), the symmetrized double integral of
`(σ_q - σ_p)(e^{-x φ_p - y φ_q} - e^{-y φ_p - x φ_q})` gives `A(x) B(y) ≤ A(y) B(x)` for
`x < y`. The argument needs only comonotone curves, a class that contains both cases of the
source.

## References

* F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
  endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
  preprint arXiv:2306.13633v3, Sections 2 to 4, Propositions 3 and 4. Locators follow the
  preprint.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal Interval

namespace Domains.Biology.Epidemiology.WaningImmunityRecurrentVaccination

/-- The laws of the random ingredients of the model of Foutel-Rodier, Charpentier and Guérin.
`infLaw` is the law of an infection history `θ`, which carries an infectiousness curve
`inf θ : ℝ → ℝ` (`λ`) and an infectious period `infPeriod θ` (`T_I`). `suscLaw` is the law of a
susceptibility history `ω`, which carries a susceptibility curve `susc ω : ℝ → ℝ` (`σ`), a
function of the time since the last immunizing event. `vacLaw` is the law of the time `T_V`
between two vaccine doses.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 2.1. -/
structure Model (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω] where
  /-- The law of an infection history. -/
  infLaw : Measure Θ
  /-- The infectiousness `λ(a)` of an infection history at age of infection `a`. -/
  inf : Θ → ℝ → ℝ
  /-- The infectious period `T_I` of an infection history. -/
  infPeriod : Θ → ℝ
  /-- The law of a susceptibility history. -/
  suscLaw : Measure Ω
  /-- The susceptibility `σ(a)` of a susceptibility history at age `a`. -/
  susc : Ω → ℝ → ℝ
  /-- The law of the time `T_V` between two vaccine doses. -/
  vacLaw : Measure ℝ

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

namespace Model

variable (M : Model Θ Ω)

/-- The hypotheses on a law of susceptibility curves: `suscLaw` is a probability measure, the
susceptibility `(ω, a) ↦ σ_ω(a)` is jointly measurable with values in `[0, 1]`, and each curve
is non-decreasing on `[0, ∞)`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 2.1. -/
structure SuscAdmissible : Prop where
  /-- The susceptibility law is a probability measure. -/
  isProbabilityMeasure_suscLaw : IsProbabilityMeasure M.suscLaw
  /-- The susceptibility is jointly measurable. -/
  measurable_susc : Measurable (Function.uncurry M.susc)
  /-- Susceptibilities are nonnegative. -/
  susc_nonneg : ∀ ω a, 0 ≤ M.susc ω a
  /-- Susceptibilities are at most one. -/
  susc_le_one : ∀ ω a, M.susc ω a ≤ 1
  /-- Each curve is non-decreasing on `[0, ∞)`. -/
  monotoneOn_susc : ∀ ω, MonotoneOn (M.susc ω) (Ici 0)

/-- The hypotheses on the law of the time between two doses: `vacLaw` is a probability measure
on `[0, ∞)` without atoms and with a finite mean.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 2.2. -/
structure VacAdmissible (ν : Measure ℝ) : Prop where
  /-- `ν` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure ν
  /-- `ν` gives no mass to `(-∞, 0)`. -/
  measure_Iio : ν (Iio 0) = 0
  /-- `ν` has no atoms. -/
  measure_singleton : ∀ t, ν {t} = 0
  /-- `ν` has a finite mean. -/
  integrable_id : Integrable id ν

/-- The standing hypotheses of the model. The infection law is a probability measure; the
infectious period `T_I` is measurable, nonnegative, integrable and has no atoms; the
infectiousness `(θ, a) ↦ λ_θ(a)` is jointly measurable, nonnegative and vanishes from the end of
the infectious period on, and `∫₀^∞ E[λ(a)] da` is finite (integrability on the product of the
infection law and Lebesgue measure on `(0, ∞)`); the susceptibility law satisfies
`SuscAdmissible`; and the law of `T_V` satisfies `VacAdmissible`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Sections 2.1 and 2.2 and eq. (9). -/
structure Admissible : Prop where
  /-- The susceptibility law satisfies `SuscAdmissible`. -/
  suscAdmissible : M.SuscAdmissible
  /-- The infection law is a probability measure. -/
  isProbabilityMeasure_infLaw : IsProbabilityMeasure M.infLaw
  /-- The infectious period is measurable. -/
  measurable_infPeriod : Measurable M.infPeriod
  /-- The infectious period is nonnegative. -/
  infPeriod_nonneg : ∀ θ, 0 ≤ M.infPeriod θ
  /-- The infectious period has a finite mean. -/
  integrable_infPeriod : Integrable M.infPeriod M.infLaw
  /-- The law of the infectious period has no atoms. -/
  infPeriod_noAtom : ∀ t, M.infLaw {θ | M.infPeriod θ = t} = 0
  /-- The infectiousness is jointly measurable. -/
  measurable_inf : Measurable (Function.uncurry M.inf)
  /-- The infectiousness is nonnegative. -/
  inf_nonneg : ∀ θ a, 0 ≤ M.inf θ a
  /-- The infectiousness vanishes from the end of the infectious period on. -/
  inf_eq_zero : ∀ θ a, M.infPeriod θ ≤ a → M.inf θ a = 0
  /-- `∫₀^∞ E[λ(a)] da` is finite. -/
  integrable_inf :
    Integrable (fun p : Θ × ℝ => M.inf p.1 p.2) (M.infLaw.prod (volume.restrict (Ioi 0)))
  /-- The law of `T_V` satisfies `VacAdmissible`. -/
  vacAdmissible : VacAdmissible M.vacLaw

/-- The basic reproduction number `R₀ = ∫₀^∞ E[λ(a)] da` (eq. (9) of the source).

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (9). -/
noncomputable def R0 : ℝ := ∫ a in Ioi 0, ∫ θ, M.inf θ a ∂M.infLaw

/-- The mean infectious period `E[T_I]`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (16). -/
noncomputable def meanInfPeriod : ℝ := ∫ θ, M.infPeriod θ ∂M.infLaw

/-- The mean time `E[T_V]` between two doses.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (12). -/
noncomputable def meanVacPeriod : ℝ := ∫ t, t ∂M.vacLaw

/-- The cumulative susceptibility `φ_ω(a) = ∫₀^a σ_ω(u) du` of a susceptibility history.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, proof of Proposition 4. -/
noncomputable def cumSusc (ω : Ω) (a : ℝ) : ℝ := ∫ u in (0 : ℝ)..a, M.susc ω u

/-- The survival function `P(T_I > a)` of the infectious period.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (13). -/
noncomputable def infSurv (a : ℝ) : ℝ := M.infLaw.real {θ | a < M.infPeriod θ}

/-- The survival function `P(T_V > a)` of the time between two doses.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, proof of Proposition 3. -/
noncomputable def vacSurv (a : ℝ) : ℝ := M.vacLaw.real (Ioi a)

end Model

/-- The hazard integral `∫ μ(a) f(a) da` of a function `f` against the hazard rate `μ` of a law
`ρ` on `ℝ`, with the source's definition `μ(a) da = ρ([a, a + da]) / ρ([a, ∞))` (eq. (6)): the
integral of `f(a) / ρ([a, ∞))` against `ρ`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (6). -/
noncomputable def hazardIntegral (ρ : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ a, f a / ρ.real (Ici a) ∂ρ

namespace Model

variable (M : Model Θ Ω)

/-- The recovery flux `∫₀^∞ μ_I(a) I(a) da` of an infected age profile `I`, for the hazard rate
`μ_I` of the infectious period.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eqs. (5) and (6). -/
noncomputable def recoveryFlux (I : ℝ → ℝ) : ℝ := hazardIntegral (M.infLaw.map M.infPeriod) I

/-- The vaccination flux `∫₀^∞ μ_V(a) S(a) da` of a susceptible age profile `S`, for the hazard
rate `μ_V` of the time between two doses.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eqs. (5) and (6). -/
noncomputable def vaccinationFlux (S : ℝ → ℝ) : ℝ := hazardIntegral M.vacLaw S

/-- The mean infectiousness `E[λ(a) | T_I > a]` of an infected individual of age `a`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (7). -/
noncomputable def condMeanInf (a : ℝ) : ℝ :=
  (∫ θ in {θ | a < M.infPeriod θ}, M.inf θ a ∂M.infLaw) / M.infSurv a

/-- The force of infection `Λ = ∫₀^∞ E[λ(a) | T_I > a] I(a) da` of an infected age profile `I`
(eq. (7) of the source).

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (7). -/
noncomputable def forceOfInfection (I : ℝ → ℝ) : ℝ := ∫ a in Ioi 0, M.condMeanInf a * I a

/-- The mean susceptibility `E_a[σ(a)] = E[σ(a) e^{-x φ(a)}] / E[e^{-x φ(a)}]` of a susceptible
individual of age `a` under the constant force of infection `x` (eq. (8) of the source).

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (8) and Section 3.1. -/
noncomputable def biasedSusc (x a : ℝ) : ℝ :=
  (∫ ω, M.susc ω a * exp (-(x * M.cumSusc ω a)) ∂M.suscLaw) /
    ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw

end Model

namespace Model

variable (M : Model Θ Ω)

/-- A stationary solution of the source's PDE system (5), in the weak sense of its eq. (10), with
age profiles `I` and `S` on `[0, ∞)` and force of infection `Λ = forceOfInfection I`:

* `I(a) = I(0) P(T_I > a)` and `S(a) = S(0) P(T_V > a) exp(-Λ ∫₀^a E_u[σ(u)] du)` for `a ≥ 0`,
  the source's profiles `I(0) exp(-∫₀^a μ_I)` and
  `S(0) exp(-∫₀^a μ_V - Λ ∫₀^a E_u[σ(u)] du)` with the survival functions in place of
  `exp(-∫₀^a μ_I)` and `exp(-∫₀^a μ_V)`, as in the source's proof of its Proposition 3;
* the boundary conditions `I(0) = Λ ∫₀^∞ E_a[σ(a)] S(a) da` and
  `S(0) = ∫₀^∞ μ_I I + ∫₀^∞ μ_V S`;
* `I(0) ≥ 0`, `S(0) ≥ 0`, both profiles are integrable on `(0, ∞)` and
  `∫₀^∞ I + ∫₀^∞ S = 1`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 3.1, eqs. (5), (13) and (14). -/
structure IsEquilibrium (I S : ℝ → ℝ) : Prop where
  /-- `I(0) ≥ 0`. -/
  infected_zero_nonneg : 0 ≤ I 0
  /-- `S(0) ≥ 0`. -/
  susceptible_zero_nonneg : 0 ≤ S 0
  /-- `I(a) = I(0) P(T_I > a)` for `a ≥ 0`. -/
  infected_eq : ∀ a, 0 ≤ a → I a = I 0 * M.infSurv a
  /-- `S(a) = S(0) P(T_V > a) exp(-Λ ∫₀^a E_u[σ(u)] du)` for `a ≥ 0`. -/
  susceptible_eq : ∀ a, 0 ≤ a → S a = S 0 * M.vacSurv a *
    exp (-(M.forceOfInfection I * ∫ u in (0 : ℝ)..a, M.biasedSusc (M.forceOfInfection I) u))
  /-- `I(0) = Λ ∫₀^∞ E_a[σ(a)] S(a) da`. -/
  infected_boundary :
    I 0 = M.forceOfInfection I * ∫ a in Ioi 0, M.biasedSusc (M.forceOfInfection I) a * S a
  /-- `S(0) = ∫₀^∞ μ_I I + ∫₀^∞ μ_V S`. -/
  susceptible_boundary : S 0 = M.recoveryFlux I + M.vaccinationFlux S
  /-- `I` is integrable on `(0, ∞)`. -/
  integrableOn_infected : IntegrableOn I (Ioi 0)
  /-- `S` is integrable on `(0, ∞)`. -/
  integrableOn_susceptible : IntegrableOn S (Ioi 0)
  /-- `∫₀^∞ I + ∫₀^∞ S = 1`. -/
  mass_eq_one : (∫ a in Ioi 0, I a) + ∫ a in Ioi 0, S a = 1

/-- An endemic equilibrium: an equilibrium with `I(0) > 0`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 3.1. -/
def IsEndemicEquilibrium (I S : ℝ → ℝ) : Prop := M.IsEquilibrium I S ∧ 0 < I 0

/-- The disease-free susceptible profile `S(a) = P(T_V > a) / E[T_V]` (eq. (12) of the source),
the source's `E[T_V]⁻¹ exp(-∫₀^a μ_V)` with the survival function in place of the
exponential.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (12). -/
noncomputable def dfeSusceptible (a : ℝ) : ℝ := M.vacSurv a / M.meanVacPeriod

/-- `E[∫₀^{T_V} e^{-x φ(a)} da]`, for independent `σ` and `T_V`: an integral against the product
of their laws.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (16). -/
noncomputable def meanExpBeforeDose (x : ℝ) : ℝ :=
  ∫ p, (∫ a in (0 : ℝ)..p.2, exp (-(x * M.cumSusc p.1 a))) ∂(M.suscLaw.prod M.vacLaw)

/-- `E[1 - e^{-x φ(T_V)}]`, for independent `σ` and `T_V`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (16). -/
noncomputable def infectBeforeDose (x : ℝ) : ℝ :=
  ∫ p, (1 - exp (-(x * M.cumSusc p.1 p.2))) ∂(M.suscLaw.prod M.vacLaw)

/-- The endemic function `F_e(x) = x E[T_I] + x E[∫₀^{T_V} e^{-x φ(a)} da] / E[1 - e^{-x φ(T_V)}]`
(eq. (16) of the source).

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (16). -/
noncomputable def endemicFunction (x : ℝ) : ℝ :=
  x * M.meanInfPeriod + x * M.meanExpBeforeDose x / M.infectBeforeDose x

/-- The infected profile `I(a) = (x / R₀) P(T_I > a)` of the endemic equilibrium with force of
infection `x`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 3 and eq. (13). -/
noncomputable def endemicInfected (x a : ℝ) : ℝ := x / M.R0 * M.infSurv a

/-- The susceptible profile `S(a) = S(0) P(T_V > a) E[e^{-x φ(a)}]` of the endemic equilibrium
with force of infection `x`, where `S(0) = (x / R₀) / E[1 - e^{-x φ(T_V)}]` (eqs. (14) and (15) of
the source).

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 3 and eqs. (14) and (15). -/
noncomputable def endemicSusceptible (x a : ℝ) : ℝ :=
  x / M.R0 / M.infectBeforeDose x * M.vacSurv a * ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw

/-- The stationary mean susceptibility `Σ = E[∫₀^{T_V} σ(a) da] / E[T_V]` (eq. (18) of the
source).

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, eq. (18). -/
noncomputable def stationarySusc : ℝ :=
  (∫ p, M.cumSusc p.1 p.2 ∂(M.suscLaw.prod M.vacLaw)) / M.meanVacPeriod

/-- The mean cumulative susceptibility `Φ(t) = ∫₀^t E[σ(a)] da`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4.2. -/
noncomputable def meanCumSusc (t : ℝ) : ℝ := ∫ a in (0 : ℝ)..t, ∫ ω, M.susc ω a ∂M.suscLaw

/-- The same susceptibility and infection laws with another law `ν` of the time between two
doses.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4. -/
def withVacLaw (ν : Measure ℝ) : Model Θ Ω := { M with vacLaw := ν }

/-- Susceptibility curves whose cumulative susceptibilities order their values: for all histories
`ω, ω'` and ages `a, b ≥ 0`, `φ_{ω'}(b) < φ_ω(a)` implies `σ_{ω'}(b) ≤ σ_ω(a)`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 4. -/
def Comonotone : Prop :=
  ∀ ω ω' a b, 0 ≤ a → 0 ≤ b → M.cumSusc ω' b < M.cumSusc ω a → M.susc ω' b ≤ M.susc ω a

end Model

/-! ### Basic properties of the susceptibility curves -/

namespace Model

variable {M : Model Θ Ω}

private theorem SuscAdmissible.measurable_susc_apply (hσ : M.SuscAdmissible) (ω : Ω) :
    Measurable (M.susc ω) :=
  hσ.measurable_susc.comp measurable_prodMk_left

private theorem SuscAdmissible.abs_susc_le (hσ : M.SuscAdmissible) (ω : Ω) (a : ℝ) :
    |M.susc ω a| ≤ 1 :=
  abs_le.2 ⟨by linarith [hσ.susc_nonneg ω a], hσ.susc_le_one ω a⟩

private theorem SuscAdmissible.intervalIntegrable_susc (hσ : M.SuscAdmissible) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (M.susc ω) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (hσ.measurable_susc_apply ω).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  change ‖M.susc ω u‖ ≤ 1
  rw [Real.norm_eq_abs]
  exact hσ.abs_susc_le ω u

private theorem SuscAdmissible.cumSusc_nonneg (hσ : M.SuscAdmissible) (ω : Ω) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ M.cumSusc ω a :=
  intervalIntegral.integral_nonneg ha fun u _ => hσ.susc_nonneg ω u

private theorem SuscAdmissible.cumSusc_le (hσ : M.SuscAdmissible) (ω : Ω) {a : ℝ} (ha : 0 ≤ a) :
    M.cumSusc ω a ≤ a := by
  have h := intervalIntegral.integral_mono_on ha (hσ.intervalIntegrable_susc ω 0 a)
    (intervalIntegrable_const (c := (1 : ℝ))) fun u _ => hσ.susc_le_one ω u
  simpa [cumSusc] using h

private theorem SuscAdmissible.continuous_cumSusc (hσ : M.SuscAdmissible) (ω : Ω) :
    Continuous (M.cumSusc ω) :=
  intervalIntegral.continuous_primitive (fun a b => hσ.intervalIntegrable_susc ω a b) 0

private theorem SuscAdmissible.measurable_cumSusc_left (hσ : M.SuscAdmissible) (a : ℝ) :
    Measurable fun ω => M.cumSusc ω a := by
  have hs : StronglyMeasurable (Function.uncurry M.susc) :=
    hσ.measurable_susc.stronglyMeasurable
  have h1 := (hs.integral_prod_right (ν := volume.restrict (Ioc 0 a))).measurable
  have h2 := (hs.integral_prod_right (ν := volume.restrict (Ioc a 0))).measurable
  exact h1.sub h2

private theorem SuscAdmissible.measurable_cumSusc (hσ : M.SuscAdmissible) :
    Measurable fun p : Ω × ℝ => M.cumSusc p.1 p.2 := by
  have h : Measurable (Function.uncurry fun (a : ℝ) (ω : Ω) => M.cumSusc ω a) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => hσ.continuous_cumSusc ω)
      hσ.measurable_cumSusc_left
  exact h.comp measurable_swap

end Model

/-! ### Laws on the half-line and hazard integrals -/

section Laws

variable {ρ : Measure ℝ}

/-- The ages `a` at which a measure `ρ` on `ℝ` leaves no mass in `[a, ∞)` form a `ρ`-null set. -/
private theorem measure_setOf_measure_Ici_eq_zero (ρ : Measure ℝ) :
    ρ {a | ρ (Ici a) = 0} = 0 := by
  set s := {a | ρ (Ici a) = 0} with hs
  by_cases hleast : ∃ a₀ ∈ s, ∀ b ∈ s, a₀ ≤ b
  · obtain ⟨a₀, ha₀, hle⟩ := hleast
    exact measure_mono_null (fun b hb => (hle b hb : a₀ ≤ b)) ha₀
  · push Not at hleast
    have hsub : s ⊆ ⋃ q ∈ {q : ℚ | ρ (Ici (q : ℝ)) = 0}, Ici (q : ℝ) := by
      intro a ha
      obtain ⟨b, hb, hba⟩ := hleast a ha
      obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn hba
      refine mem_iUnion₂.2 ⟨q, ?_, le_of_lt hqa⟩
      exact measure_mono_null (Ici_subset_Ici.2 hbq.le) hb
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Set.to_countable _)).2 ?_)
    intro q hq
    exact hq

/-- For a measure without atoms, `ρ([a, ∞)) = ρ((a, ∞))`. -/
private theorem measure_Ici_eq_measure_Ioi (hρ : ∀ t, ρ {t} = 0) (a : ℝ) :
    ρ (Ici a) = ρ (Ioi a) := by
  refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
  calc ρ (Ici a) ≤ ρ ({a} ∪ Ioi a) := measure_mono fun b (hb : a ≤ b) => by
          rcases hb.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
    _ ≤ ρ {a} + ρ (Ioi a) := measure_union_le _ _
    _ = ρ (Ioi a) := by rw [hρ a, zero_add]

/-- **Hazard integral of a survival profile.** For a finite measure `ρ` on `ℝ` without atoms and
a `ρ`-integrable `g`, `∫ (c P(T > a) g(a)) / P(T ≥ a) dρ(a) = c ∫ g dρ`. -/
private theorem integral_mul_measureReal_Ioi_div [IsFiniteMeasure ρ] (hρ : ∀ t, ρ {t} = 0) (c : ℝ)
    (g : ℝ → ℝ) :
    ∫ a, c * ρ.real (Ioi a) * g a / ρ.real (Ici a) ∂ρ = c * ∫ a, g a ∂ρ := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hnull : ∀ᵐ a ∂ρ, ρ (Ici a) ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (measure_setOf_measure_Ici_eq_zero ρ)
  filter_upwards [hnull] with a ha
  have hpos : ρ.real (Ici a) ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨ha, measure_ne_top _ _⟩
  rw [measureReal_def, measureReal_def, ← measure_Ici_eq_measure_Ioi hρ a, ← measureReal_def]
  field_simp

/-- For a probability measure `ρ` on `[0, ∞)` without atoms, `ρ((0, ∞)) = 1`. -/
private theorem measureReal_Ioi_zero_eq_one [IsProbabilityMeasure ρ] (h0 : ρ (Iio 0) = 0)
    (hρ : ∀ t, ρ {t} = 0) : ρ.real (Ioi 0) = 1 := by
  have h : ρ (Iic 0) = 0 := by
    rw [← Iio_union_right]
    exact measure_union_null h0 (hρ 0)
  have hc : Ioi (0 : ℝ) = (Iic 0)ᶜ := compl_Iic.symm
  rw [hc, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, h]
  simp

/-- A probability measure on `[0, ∞)` without atoms gives mass one to `(0, ∞)`. -/
private theorem ae_pos [IsProbabilityMeasure ρ] (h0 : ρ (Iio 0) = 0) (hρ : ∀ t, ρ {t} = 0) :
    ∀ᵐ t ∂ρ, 0 < t := by
  have h : ρ (Iic 0) = 0 := by
    rw [← Iio_union_right]
    exact measure_union_null h0 (hρ 0)
  rw [ae_iff]
  simpa [not_lt] using (show ρ {a : ℝ | a ≤ 0} = 0 from h)

/-- **Layer cake.** For a law `ρ` of a nonnegative integrable variable,
`∫₀^∞ P(T > a) da = E[T]`, and the survival function is integrable on `(0, ∞)`. -/
private theorem integral_measureReal_Ioi [IsFiniteMeasure ρ] (h0 : ρ (Iio 0) = 0)
    (hi : Integrable id ρ) :
    IntegrableOn (fun a => ρ.real (Ioi a)) (Ioi 0) ∧
      ∫ a in Ioi 0, ρ.real (Ioi a) = ∫ t, t ∂ρ := by
  have hnn : 0 ≤ᵐ[ρ] (id : ℝ → ℝ) := by
    rw [EventuallyLE, ae_iff]
    simpa [not_le] using (show ρ {a : ℝ | a < 0} = 0 from h0)
  refine ⟨?_, ?_⟩
  · have key := lintegral_eq_lintegral_meas_lt ρ hnn hi.aemeasurable
    have hfin : ∫⁻ t in Ioi 0, ρ {a : ℝ | t < id a} < ∞ := by
      rw [← key]
      exact hi.lintegral_lt_top
    refine ⟨(Antitone.measurable fun x y hxy => ?_).aestronglyMeasurable, ?_⟩
    · exact measureReal_mono (Ioi_subset_Ioi hxy)
    · rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun t => ?_)) hfin
      rw [Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rfl
  · exact (hi.integral_eq_integral_meas_lt hnn).symm

end Laws

/-! ### The infected profile -/

namespace Model

variable {M : Model Θ Ω}

private theorem Admissible.infSurv_eq (hM : M.Admissible) (a : ℝ) :
    M.infSurv a = (M.infLaw.map M.infPeriod).real (Ioi a) := by
  rw [infSurv, measureReal_def, measureReal_def, Measure.map_apply hM.measurable_infPeriod
    measurableSet_Ioi]
  rfl

private theorem Admissible.isProbabilityMeasure_infPeriodLaw (hM : M.Admissible) :
    IsProbabilityMeasure (M.infLaw.map M.infPeriod) :=
  have := hM.isProbabilityMeasure_infLaw
  inferInstance

private theorem Admissible.infPeriodLaw_singleton (hM : M.Admissible) (t : ℝ) :
    M.infLaw.map M.infPeriod {t} = 0 := by
  rw [Measure.map_apply hM.measurable_infPeriod (measurableSet_singleton t)]
  exact hM.infPeriod_noAtom t

private theorem Admissible.infPeriodLaw_Iio (hM : M.Admissible) :
    M.infLaw.map M.infPeriod (Iio 0) = 0 := by
  rw [Measure.map_apply hM.measurable_infPeriod measurableSet_Iio]
  convert measure_empty (μ := M.infLaw)
  ext θ
  simpa using hM.infPeriod_nonneg θ

private theorem Admissible.integrable_infPeriodLaw (hM : M.Admissible) :
    Integrable id (M.infLaw.map M.infPeriod) :=
  (integrable_map_measure aestronglyMeasurable_id hM.measurable_infPeriod.aemeasurable).2
    hM.integrable_infPeriod

private theorem Admissible.integral_infPeriodLaw (hM : M.Admissible) :
    ∫ t, t ∂(M.infLaw.map M.infPeriod) = M.meanInfPeriod := by
  rw [integral_map (f := fun t => t) hM.measurable_infPeriod.aemeasurable
    measurable_id.aestronglyMeasurable]
  rfl

/-- `∫₀^∞ P(T_I > a) da = E[T_I]`, with integrability of the survival function. -/
private theorem Admissible.integral_infSurv (hM : M.Admissible) :
    IntegrableOn M.infSurv (Ioi 0) ∧ ∫ a in Ioi 0, M.infSurv a = M.meanInfPeriod := by
  have := hM.isProbabilityMeasure_infPeriodLaw
  have h := integral_measureReal_Ioi hM.infPeriodLaw_Iio hM.integrable_infPeriodLaw
  have he : M.infSurv = fun a => (M.infLaw.map M.infPeriod).real (Ioi a) :=
    funext hM.infSurv_eq
  rw [he]
  exact ⟨h.1, h.2.trans hM.integral_infPeriodLaw⟩

private theorem Admissible.infSurv_zero (hM : M.Admissible) : M.infSurv 0 = 1 := by
  have := hM.isProbabilityMeasure_infPeriodLaw
  rw [hM.infSurv_eq]
  exact measureReal_Ioi_zero_eq_one hM.infPeriodLaw_Iio hM.infPeriodLaw_singleton

private theorem Admissible.infSurv_nonneg (_hM : M.Admissible) (a : ℝ) : 0 ≤ M.infSurv a :=
  measureReal_nonneg

private theorem Admissible.measurable_infSurv (hM : M.Admissible) : Measurable M.infSurv := by
  refine Antitone.measurable fun x y hxy => ?_
  rw [hM.infSurv_eq, hM.infSurv_eq]
  have := hM.isProbabilityMeasure_infPeriodLaw
  exact measureReal_mono (Ioi_subset_Ioi hxy)

/-- The mean infectious period is positive. -/
private theorem Admissible.meanInfPeriod_pos (hM : M.Admissible) : 0 < M.meanInfPeriod := by
  have := hM.isProbabilityMeasure_infPeriodLaw
  have hpos := ae_pos hM.infPeriodLaw_Iio hM.infPeriodLaw_singleton
  rw [← hM.integral_infPeriodLaw]
  refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun t ht => ht.le)
    hM.integrable_infPeriodLaw).2 ?_
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0) fun t (ht : 0 < t) => ht.ne')
  have h1 := measureReal_Ioi_zero_eq_one hM.infPeriodLaw_Iio hM.infPeriodLaw_singleton
  rw [measureReal_def] at h1
  have : M.infLaw.map M.infPeriod (Ioi 0) ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  exact pos_iff_ne_zero.2 this

/-- `E[λ(a) | T_I > a] P(T_I > a) = E[λ(a)]`: the infectiousness vanishes after the infectious
period. -/
private theorem Admissible.condMeanInf_mul_infSurv (hM : M.Admissible) (a : ℝ) :
    M.condMeanInf a * M.infSurv a = ∫ θ, M.inf θ a ∂M.infLaw := by
  have hmeas : MeasurableSet {θ | a < M.infPeriod θ} := measurableSet_lt measurable_const
    hM.measurable_infPeriod
  have hfull : ∫ θ in {θ | a < M.infPeriod θ}, M.inf θ a ∂M.infLaw =
      ∫ θ, M.inf θ a ∂M.infLaw := by
    rw [← integral_indicator hmeas]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    by_cases h : a < M.infPeriod θ
    · simp [Set.indicator_of_mem (show θ ∈ {θ | a < M.infPeriod θ} from h)]
    · rw [Set.indicator_of_notMem (show θ ∉ {θ | a < M.infPeriod θ} from h)]
      exact (hM.inf_eq_zero θ a (not_lt.1 h)).symm
  by_cases h0 : M.infSurv a = 0
  · rw [h0, mul_zero, ← hfull]
    have : M.infLaw {θ | a < M.infPeriod θ} = 0 := by
      have := hM.isProbabilityMeasure_infLaw
      rw [infSurv, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top _ _)
    rw [setIntegral_measure_zero _ this]
  · rw [condMeanInf, div_mul_cancel₀ _ h0, hfull]

private theorem Admissible.R0_nonneg (hM : M.Admissible) : 0 ≤ M.R0 :=
  setIntegral_nonneg measurableSet_Ioi fun a _ => integral_nonneg fun θ => hM.inf_nonneg θ a

/-- The force of infection of an infected profile `I(a) = c P(T_I > a)` is `c R₀`. -/
private theorem Admissible.forceOfInfection_eq (hM : M.Admissible) {I : ℝ → ℝ} {c : ℝ}
    (hI : ∀ a, 0 ≤ a → I a = c * M.infSurv a) : M.forceOfInfection I = c * M.R0 := by
  rw [forceOfInfection, R0, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
  rw [hI a ha.le, ← hM.condMeanInf_mul_infSurv a]
  ring

/-- The recovery flux of an infected profile `I(a) = c P(T_I > a)` is `c`. -/
private theorem Admissible.recoveryFlux_eq (hM : M.Admissible) {I : ℝ → ℝ} {c : ℝ}
    (hI : ∀ a, 0 ≤ a → I a = c * M.infSurv a) : M.recoveryFlux I = c := by
  have := hM.isProbabilityMeasure_infPeriodLaw
  have hpos := ae_pos hM.infPeriodLaw_Iio hM.infPeriodLaw_singleton
  have h := integral_mul_measureReal_Ioi_div hM.infPeriodLaw_singleton c (fun _ => 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [recoveryFlux, hazardIntegral, ← h]
  refine integral_congr_ae (hpos.mono fun a ha => ?_)
  simp only
  rw [hI a ha.le, hM.infSurv_eq]

end Model

/-! ### Expectations under independent susceptibility curves and dose times -/

namespace Model

variable {M : Model Θ Ω}

/-- **Fubini for the dose window.** For a jointly measurable bounded `G`, independent `σ` and a
law of `T_V` on `[0, ∞)` with finite mean,
`∫₀^∞ P(T_V > a) E[G(σ, a)] da = E[∫₀^{T_V} G(σ, a) da]`. -/
private theorem integral_vacSurv_mul (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw)
    {G : Ω → ℝ → ℝ} (hG : Measurable (Function.uncurry G)) {C : ℝ}
    (hC : ∀ ω a, 0 ≤ a → |G ω a| ≤ C) :
    ∫ a in Ioi 0, M.vacSurv a * ∫ ω, G ω a ∂M.suscLaw =
      ∫ p, (∫ a in (0 : ℝ)..p.2, G p.1 a) ∂(M.suscLaw.prod M.vacLaw) := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  set P := M.suscLaw
  set ν := M.vacLaw
  set μ₃ := (P.prod ν).prod (volume.restrict (Ioi (0 : ℝ)))
  set F : (Ω × ℝ) × ℝ → ℝ := fun q => (Iio q.1.2).indicator (G q.1.1) q.2 with hFdef
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ω₀ 0 le_rfl)
  have hFm : Measurable F := by
    refine Measurable.ite ?_ (hG.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_const
    exact measurableSet_lt measurable_snd measurable_fst.snd
  have hFb : ∀ q : (Ω × ℝ) × ℝ, 0 ≤ q.2 → ‖F q‖ ≤ C := by
    intro q hq
    simp only [hFdef, Set.indicator]
    split_ifs
    · exact hC _ _ hq
    · simpa using hC0
  -- integrability of `F` on the triple product
  have hsec : ∀ p : Ω × ℝ, Integrable (fun a => F (p, a)) (volume.restrict (Ioi 0)) := by
    intro p
    change Integrable ((Iio p.2).indicator (G p.1)) _
    refine (integrable_indicator_iff measurableSet_Iio).2 ?_
    refine Measure.integrableOn_of_bounded (M := C) ?_
      (hG.comp measurable_prodMk_left).aestronglyMeasurable ?_
    swap
    · filter_upwards [ae_restrict_of_ae (s := Iio p.2)
        (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))))] with a ha
      exact hC _ _ (le_of_lt ha)
    rw [Measure.restrict_apply measurableSet_Iio]
    exact ne_of_lt ((measure_mono (show Iio p.2 ∩ Ioi 0 ⊆ Ioo 0 p.2 from
      fun a ha => ⟨ha.2, ha.1⟩)).trans_lt measure_Ioo_lt_top)
  have hsecnorm : ∀ p : Ω × ℝ, ∫ a, ‖F (p, a)‖ ∂(volume.restrict (Ioi 0)) ≤ C * |p.2| := by
    intro p
    have hle : ∀ a, ‖F (p, a)‖ ≤ (Ioo 0 p.2).indicator (fun _ => C) a ∨ a ≤ 0 := by
      intro a
      by_cases ha : a ≤ 0
      · exact Or.inr ha
      refine Or.inl ?_
      simp only [hFdef, Set.indicator]
      split_ifs with h1 h2 h2
      · exact hC _ _ (le_of_not_ge ha)
      · exact absurd ⟨lt_of_not_ge ha, h1⟩ h2
      · simpa using hC0
      · simp
    calc ∫ a, ‖F (p, a)‖ ∂(volume.restrict (Ioi 0))
        ≤ ∫ a, (Ioo 0 p.2).indicator (fun _ => C) a ∂(volume.restrict (Ioi 0)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun a => norm_nonneg _) ?_ ?_
          · refine (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const ?_)
            rw [Measure.restrict_apply measurableSet_Ioo]
            exact ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
            exact (hle a).resolve_right (not_le.2 ha)
      _ = C * (volume.restrict (Ioi 0)).real (Ioo 0 p.2) := by
          rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_comm]
      _ ≤ C * |p.2| := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo,
            show Ioo 0 p.2 ∩ Ioi 0 = Ioo 0 p.2 from inter_eq_left.2 Ioo_subset_Ioi_self]
          rcases le_total p.2 0 with h | h
          · rw [Ioo_eq_empty (not_lt.2 h)]
            simp
          · rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), abs_of_nonneg h, sub_zero]
  have hFi : Integrable F μ₃ := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨ae_of_all _ hsec, ?_⟩
    refine Integrable.mono' ((hν.integrable_id.abs.comp_snd P).const_mul C) ?_ ?_
    · exact hFm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun a => norm_nonneg _)]
      exact hsecnorm p
  -- the two iterated integrals
  have hleft : ∫ q, F q ∂μ₃ = ∫ p, (∫ a in (0 : ℝ)..p.2, G p.1 a) ∂(P.prod ν) := by
    rw [integral_prod F hFi]
    have hpos : ∀ᵐ p ∂(P.prod ν), 0 ≤ p.2 := by
      have h0 : ∀ᵐ t ∂ν, 0 ≤ t := by
        rw [ae_iff]
        simpa [not_le] using (show ν {a : ℝ | a < 0} = 0 from hν.measure_Iio)
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)]
      exact ae_of_all _ fun _ => h0
    refine integral_congr_ae (hpos.mono fun p hp => ?_)
    simp only [hFdef]
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      intervalIntegral.integral_of_le hp, integral_Ioc_eq_integral_Ioo,
      (show Iio p.2 ∩ Ioi 0 = Ioo 0 p.2 by ext; simp [and_comm])]
  have hright : ∫ q, F q ∂μ₃ = ∫ a in Ioi 0, M.vacSurv a * ∫ ω, G ω a ∂P := by
    rw [integral_prod_symm F hFi]
    refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
    have hint : Integrable (fun p : Ω × ℝ => F (p, a)) (P.prod ν) :=
      Integrable.of_bound (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        C (ae_of_all _ fun p => hFb _ ha.le)
    rw [integral_prod _ hint]
    simp only [hFdef]
    have hinner : ∀ ω, ∫ t, (Iio t).indicator (G ω) a ∂ν = ν.real (Ioi a) * G ω a := by
      intro ω
      have : (fun t => (Iio t).indicator (G ω) a) = (Ioi a).indicator (fun _ => G ω a) := by
        ext t
        by_cases h : a < t <;> simp [Set.indicator, h]
      rw [this, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul]
    simp_rw [hinner]
    rw [integral_const_mul]
    rfl
  rw [← hright, hleft]

end Model

/-! ### The susceptible profile under a constant force of infection -/

-- A function `S` with `S t = 1 - ∫ u in b..t, hazard u * S u` on `[b, T]` is
-- `exp (-∫ u in b..t, hazard u)` there (the argument of the private lemma of the same name in
-- `MathlibExt.Probability.Reliability.HazardRate`).
private theorem eq_exp_of_volterra {hazard S : ℝ → ℝ} {b T : ℝ} (hbT : b ≤ T)
    (hHi : IntervalIntegrable hazard volume b T)
    (hg : IntervalIntegrable (fun u => hazard u * S u) volume b T)
    (hS : ∀ t ∈ Icc b T, S t = 1 - ∫ u in b..t, hazard u * S u) :
    ∀ t ∈ Icc b T, S t = Real.exp (-∫ u in b..t, hazard u) := by
  have hb : b ∈ uIcc b T := left_mem_uIcc
  have hGac := hg.absolutelyContinuousOnInterval_intervalIntegral hb
  have hHac := hHi.absolutelyContinuousOnInterval_intervalIntegral hb
  obtain ⟨C, hC⟩ := hHac.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-C) C) isCompact_Icc
  have hEac : AbsolutelyContinuousOnInterval
      (Real.exp ∘ fun t => ∫ u in b..t, hazard u) b T :=
    hK.comp_absolutelyContinuousOnInterval (fun x hx => abs_le.1 (hC x hx)) hHac
  have h1ac : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) b T :=
    (contDiffOn_const (c := (1 : ℝ))).absolutelyContinuousOnInterval
  have hΦac := (h1ac.sub hGac).mul hEac
  have hderiv : ∀ᵐ x, x ∈ uIcc b T → HasDerivAt
      (((fun _ : ℝ => (1 : ℝ)) - fun t => ∫ u in b..t, hazard u * S u) *
        (Real.exp ∘ fun t => ∫ u in b..t, hazard u)) 0 x := by
    filter_upwards [hg.ae_hasDerivAt_integral, hHi.ae_hasDerivAt_integral] with x hx1 hx2 hx
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hx1 hx b hb)).mul (hx2 hx b hb).exp
    have hSx : S x = 1 - ∫ u in b..x, hazard u * S u := hS x (by rwa [uIcc_of_le hbT] at hx)
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [hSx]
    ring
  obtain ⟨c, hc⟩ := hΦac.const_of_ae_hasDerivAt_zero hderiv
  have hcb : c = 1 := by
    have := hc b hb
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, intervalIntegral.integral_same,
      sub_zero, Real.exp_zero, mul_one] at this
    exact this.symm
  intro t ht
  have h := hc t (by rwa [uIcc_of_le hbT])
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, hcb] at h
  rw [hS t ht, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h

private theorem abs_le_abs_of_mem_uIoc {u a : ℝ} (hu : u ∈ Ι (0 : ℝ) a) : |u| ≤ |a| := by
  rcases le_total 0 a with h | h
  · rw [uIoc_of_le h] at hu
    rw [abs_of_pos hu.1, abs_of_nonneg h]
    exact hu.2
  · rw [uIoc_of_ge h] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos h]
    linarith [hu.1]

namespace Model

variable {M : Model Θ Ω}

private theorem SuscAdmissible.abs_cumSusc_le (hσ : M.SuscAdmissible) (ω : Ω) (a : ℝ) :
    |M.cumSusc ω a| ≤ |a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := 1)
    (f := M.susc ω) fun u _ => by rw [Real.norm_eq_abs]; exact hσ.abs_susc_le ω u
  simpa [cumSusc] using h

private theorem SuscAdmissible.measurable_expCum (hσ : M.SuscAdmissible) (x : ℝ) :
    Measurable fun p : Ω × ℝ => exp (-(x * M.cumSusc p.1 p.2)) :=
  (hσ.measurable_cumSusc.const_mul x).neg.exp

private theorem SuscAdmissible.measurable_suscExpCum (hσ : M.SuscAdmissible) (x : ℝ) :
    Measurable fun p : Ω × ℝ => M.susc p.1 p.2 * exp (-(x * M.cumSusc p.1 p.2)) :=
  hσ.measurable_susc.mul (hσ.measurable_expCum x)

private theorem SuscAdmissible.exp_le (hσ : M.SuscAdmissible) (x : ℝ) (ω : Ω) (a : ℝ) :
    exp (-(x * M.cumSusc ω a)) ≤ exp (|x| * |a|) := by
  refine exp_le_exp.2 ?_
  calc -(x * M.cumSusc ω a) ≤ |x * M.cumSusc ω a| := neg_le_abs _
    _ = |x| * |M.cumSusc ω a| := abs_mul _ _
    _ ≤ |x| * |a| := mul_le_mul_of_nonneg_left (hσ.abs_cumSusc_le ω a) (abs_nonneg _)

private theorem SuscAdmissible.integrable_exp (hσ : M.SuscAdmissible) (x a : ℝ) :
    Integrable (fun ω => exp (-(x * M.cumSusc ω a))) M.suscLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  refine Integrable.of_bound ((hσ.measurable_expCum x).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (exp (|x| * |a|))
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact hσ.exp_le x ω a

private theorem SuscAdmissible.integrable_suscExp (hσ : M.SuscAdmissible) (x a : ℝ) :
    Integrable (fun ω => M.susc ω a * exp (-(x * M.cumSusc ω a))) M.suscLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  refine Integrable.of_bound ((hσ.measurable_suscExpCum x).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (exp (|x| * |a|))
    (ae_of_all _ fun ω => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  calc |M.susc ω a| * exp (-(x * M.cumSusc ω a)) ≤ 1 * exp (|x| * |a|) :=
        mul_le_mul (hσ.abs_susc_le ω a) (hσ.exp_le x ω a) (exp_pos _).le zero_le_one
    _ = exp (|x| * |a|) := one_mul _

/-- `E[e^{-x φ(a)}] > 0`. -/
private theorem SuscAdmissible.integral_exp_pos (hσ : M.SuscAdmissible) (x a : ℝ) :
    0 < ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  refine (integral_pos_iff_support_of_nonneg (fun ω => (exp_pos _).le)
    (hσ.integrable_exp x a)).2 ?_
  rw [Function.support_eq_univ fun ω => (exp_pos _).ne', measure_univ]
  exact zero_lt_one

/-- For one curve, `∫₀^a x σ(u) e^{-x φ(u)} du = 1 - e^{-x φ(a)}`. -/
private theorem SuscAdmissible.integral_mul_susc_exp (hσ : M.SuscAdmissible) (ω : Ω) (x a : ℝ) :
    ∫ u in (0 : ℝ)..a, x * (M.susc ω u * exp (-(x * M.cumSusc ω u))) =
      1 - exp (-(x * M.cumSusc ω a)) := by
  have h := ProbabilityTheory.integral_mul_exp_neg_integral (hazard := fun u => x * M.susc ω u)
    (b := 0) (t := a) ((hσ.intervalIntegrable_susc ω 0 a).const_mul x)
  simp only [intervalIntegral.integral_const_mul] at h
  simpa only [cumSusc, mul_assoc] using h

/-- **Survival under a constant force of infection.**
`E[e^{-x φ(a)}] = 1 - ∫₀^a x E[σ(u) e^{-x φ(u)}] du`. -/
private theorem SuscAdmissible.integral_exp_eq (hσ : M.SuscAdmissible) (x a : ℝ) :
    ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw =
      1 - ∫ u in (0 : ℝ)..a, x * ∫ ω, M.susc ω u * exp (-(x * M.cumSusc ω u)) ∂M.suscLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  have hfin : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) a)) :=
    isFiniteMeasure_restrict.2 ((measure_mono uIoc_subset_uIcc).trans_lt
      isCompact_uIcc.measure_lt_top).ne
  have hint : Integrable (Function.uncurry fun (u : ℝ) (ω : Ω) =>
      x * (M.susc ω u * exp (-(x * M.cumSusc ω u))))
      ((volume.restrict (Ι (0 : ℝ) a)).prod M.suscLaw) := by
    refine Integrable.of_bound (((hσ.measurable_suscExpCum x).const_mul x).comp
      measurable_swap).aestronglyMeasurable (|x| * exp (|x| * |a|)) ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Ι (0 : ℝ) a)).prod M.suscLaw), p.1 ∈ Ι (0 : ℝ) a := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_uIoc)]
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      exact ae_of_all _ fun _ => hu
    filter_upwards [hmem] with p hp
    simp only [Function.uncurry]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hpa : |p.1| ≤ |a| := abs_le_abs_of_mem_uIoc hp
    calc |x| * (|M.susc p.2 p.1| * exp (-(x * M.cumSusc p.2 p.1)))
        ≤ |x| * (1 * exp (|x| * |a|)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hσ.abs_susc_le _ _) ?_
            (exp_pos _).le zero_le_one) (abs_nonneg _)
          exact (hσ.exp_le x _ _).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hpa
            (abs_nonneg _)))
      _ = |x| * exp (|x| * |a|) := by ring
  calc ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw
      = ∫ ω, (1 - ∫ u in (0 : ℝ)..a, x * (M.susc ω u * exp (-(x * M.cumSusc ω u))))
          ∂M.suscLaw := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only
        rw [hσ.integral_mul_susc_exp ω x a]
        ring
    _ = 1 - ∫ ω, (∫ u in (0 : ℝ)..a, x * (M.susc ω u * exp (-(x * M.cumSusc ω u))))
          ∂M.suscLaw := by
        rw [integral_sub (integrable_const 1), integral_const, probReal_univ, one_smul]
        refine (integrable_congr (ae_of_all _ fun ω => ?_)).2
          ((integrable_const 1).sub (hσ.integrable_exp x a))
        simp only [Pi.sub_apply]
        exact hσ.integral_mul_susc_exp ω x a
    _ = 1 - ∫ u in (0 : ℝ)..a, x * ∫ ω, M.susc ω u * exp (-(x * M.cumSusc ω u))
          ∂M.suscLaw := by
        rw [← intervalIntegral_integral_swap hint]
        simp_rw [integral_const_mul]

private theorem SuscAdmissible.biasedSusc_nonneg (hσ : M.SuscAdmissible) (x a : ℝ) :
    0 ≤ M.biasedSusc x a :=
  div_nonneg (integral_nonneg fun ω => mul_nonneg (hσ.susc_nonneg ω a) (exp_pos _).le)
    (integral_nonneg fun _ => (exp_pos _).le)

private theorem SuscAdmissible.biasedSusc_le_one (hσ : M.SuscAdmissible) (x a : ℝ) :
    M.biasedSusc x a ≤ 1 := by
  refine div_le_one_of_le₀ (integral_mono (hσ.integrable_suscExp x a) (hσ.integrable_exp x a)
    fun ω => ?_) (integral_nonneg fun ω => (exp_pos _).le)
  calc M.susc ω a * exp (-(x * M.cumSusc ω a)) ≤ 1 * exp (-(x * M.cumSusc ω a)) :=
        mul_le_mul_of_nonneg_right (hσ.susc_le_one ω a) (exp_pos _).le
    _ = _ := one_mul _

private theorem SuscAdmissible.measurable_biasedSusc (hσ : M.SuscAdmissible) (x : ℝ) :
    Measurable (M.biasedSusc x) := by
  have := hσ.isProbabilityMeasure_suscLaw
  have h1 := (((hσ.measurable_suscExpCum x).comp
    measurable_swap).stronglyMeasurable.integral_prod_right
    (f := fun (a : ℝ) (ω : Ω) => M.susc ω a * exp (-(x * M.cumSusc ω a)))
    (ν := M.suscLaw)).measurable
  have h2 := (((hσ.measurable_expCum x).comp
    measurable_swap).stronglyMeasurable.integral_prod_right
    (f := fun (a : ℝ) (ω : Ω) => exp (-(x * M.cumSusc ω a))) (ν := M.suscLaw)).measurable
  exact h1.div h2

/-- `E_a[σ(a)] E[e^{-x φ(a)}] = E[σ(a) e^{-x φ(a)}]`. -/
private theorem SuscAdmissible.biasedSusc_mul (hσ : M.SuscAdmissible) (x a : ℝ) :
    M.biasedSusc x a * ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw =
      ∫ ω, M.susc ω a * exp (-(x * M.cumSusc ω a)) ∂M.suscLaw :=
  div_mul_cancel₀ _ (hσ.integral_exp_pos x a).ne'

private theorem SuscAdmissible.norm_integral_suscExp_le (hσ : M.SuscAdmissible) (x a : ℝ) :
    ‖∫ ω, M.susc ω a * exp (-(x * M.cumSusc ω a)) ∂M.suscLaw‖ ≤ exp (|x| * |a|) := by
  have := hσ.isProbabilityMeasure_suscLaw
  refine (norm_integral_le_of_norm_le_const (C := exp (|x| * |a|))
    (ae_of_all _ fun ω => ?_)).trans (by simp)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  calc |M.susc ω a| * exp (-(x * M.cumSusc ω a)) ≤ 1 * exp (|x| * |a|) :=
        mul_le_mul (hσ.abs_susc_le ω a) (hσ.exp_le x ω a) (exp_pos _).le zero_le_one
    _ = exp (|x| * |a|) := one_mul _

/-- **The biased mean susceptibility integrates to the survival function.** For a
susceptibility law satisfying `SuscAdmissible`, every real `x` and every `a ≥ 0`,
`exp(-x ∫₀^a E_u[σ(u)] du) = E[e^{-x φ(a)}]`, where `E_u[σ(u)]` is `biasedSusc x u` (the step from
eq. (14) of the source to its second form).

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 3.1, eq. (14). -/
theorem SuscAdmissible.exp_neg_integral_biasedSusc (hσ : M.SuscAdmissible) (x : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    exp (-(x * ∫ u in (0 : ℝ)..a, M.biasedSusc x u)) =
      ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw := by
  have hHi : ∀ t, IntervalIntegrable (fun u => x * M.biasedSusc x u) volume 0 t := by
    intro t
    refine (intervalIntegrable_const (c := |x|)).mono_fun'
      ((hσ.measurable_biasedSusc x).const_mul x).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    change ‖x * M.biasedSusc x u‖ ≤ |x|
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hσ.biasedSusc_nonneg x u)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hσ.biasedSusc_le_one x u)
  have hprod : ∀ u, x * M.biasedSusc x u * ∫ ω, exp (-(x * M.cumSusc ω u)) ∂M.suscLaw =
      x * ∫ ω, M.susc ω u * exp (-(x * M.cumSusc ω u)) ∂M.suscLaw := by
    intro u
    rw [mul_assoc, hσ.biasedSusc_mul]
  have hN : Measurable fun u => ∫ ω, M.susc ω u * exp (-(x * M.cumSusc ω u)) ∂M.suscLaw := by
    have := hσ.isProbabilityMeasure_suscLaw
    exact (((hσ.measurable_suscExpCum x).comp
      measurable_swap).stronglyMeasurable.integral_prod_right
      (f := fun (a : ℝ) (ω : Ω) => M.susc ω a * exp (-(x * M.cumSusc ω a)))
      (ν := M.suscLaw)).measurable
  have hg : IntervalIntegrable (fun u => x * M.biasedSusc x u *
      ∫ ω, exp (-(x * M.cumSusc ω u)) ∂M.suscLaw) volume 0 a := by
    simp_rw [hprod]
    refine (intervalIntegrable_const (c := |x| * exp (|x| * |a|))).mono_fun'
      (hN.const_mul x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hσ.norm_integral_suscExp_le x u).trans ?_) (abs_nonneg _)
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le_abs_of_mem_uIoc hu) (abs_nonneg _))
  have hS : ∀ t ∈ Icc 0 a, (∫ ω, exp (-(x * M.cumSusc ω t)) ∂M.suscLaw) =
      1 - ∫ u in (0 : ℝ)..t, x * M.biasedSusc x u *
        ∫ ω, exp (-(x * M.cumSusc ω u)) ∂M.suscLaw := by
    intro t _
    simp_rw [hprod]
    exact hσ.integral_exp_eq x t
  have h := eq_exp_of_volterra (S := fun t => ∫ ω, exp (-(x * M.cumSusc ω t)) ∂M.suscLaw)
    ha (hHi a) hg hS a ⟨ha, le_rfl⟩
  rw [h, intervalIntegral.integral_const_mul]

end Model

/-! ### Integrals of the susceptible profile -/

namespace Model

variable {M : Model Θ Ω}

private theorem VacAdmissible.ae_nonneg {ν : Measure ℝ} (hν : VacAdmissible ν) :
    ∀ᵐ t ∂ν, 0 ≤ t := by
  rw [ae_iff]
  simpa [not_le] using (show ν {a : ℝ | a < 0} = 0 from hν.measure_Iio)

private theorem VacAdmissible.ae_nonneg_prod {ν : Measure ℝ} (hν : VacAdmissible ν) (P : Measure Ω)
    [SFinite P] : ∀ᵐ p ∂(P.prod ν), 0 ≤ p.2 := by
  have := hν.isProbabilityMeasure
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => hν.ae_nonneg

private theorem vacSurv_zero (hν : VacAdmissible M.vacLaw) : M.vacSurv 0 = 1 := by
  have := hν.isProbabilityMeasure
  exact measureReal_Ioi_zero_eq_one hν.measure_Iio hν.measure_singleton

private theorem vacSurv_nonneg (a : ℝ) : 0 ≤ M.vacSurv a := measureReal_nonneg

private theorem vacSurv_le_one (hν : VacAdmissible M.vacLaw) (a : ℝ) : M.vacSurv a ≤ 1 := by
  have := hν.isProbabilityMeasure
  exact measureReal_le_one

private theorem measurable_vacSurv (hν : VacAdmissible M.vacLaw) : Measurable M.vacSurv := by
  have := hν.isProbabilityMeasure
  exact Antitone.measurable fun x y hxy => measureReal_mono (Ioi_subset_Ioi hxy)

/-- `∫₀^∞ P(T_V > a) da = E[T_V]`, with integrability of the survival function. -/
private theorem integral_vacSurv (hν : VacAdmissible M.vacLaw) :
    IntegrableOn M.vacSurv (Ioi 0) ∧ ∫ a in Ioi 0, M.vacSurv a = M.meanVacPeriod := by
  have := hν.isProbabilityMeasure
  exact integral_measureReal_Ioi hν.measure_Iio hν.integrable_id

private theorem meanVacPeriod_pos (hν : VacAdmissible M.vacLaw) : 0 < M.meanVacPeriod := by
  have := hν.isProbabilityMeasure
  have hpos := ae_pos hν.measure_Iio hν.measure_singleton
  refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun t ht => ht.le)
    hν.integrable_id).2 ?_
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0) fun t (ht : 0 < t) => ht.ne')
  have h1 := measureReal_Ioi_zero_eq_one hν.measure_Iio hν.measure_singleton
  rw [measureReal_def] at h1
  refine pos_iff_ne_zero.2 fun h => ?_
  rw [h] at h1
  simp at h1

private theorem cumSusc_zero (ω : Ω) : M.cumSusc ω 0 = 0 := intervalIntegral.integral_same

private theorem SuscAdmissible.integral_exp_zero (hσ : M.SuscAdmissible) (x : ℝ) :
    ∫ ω, exp (-(x * M.cumSusc ω 0)) ∂M.suscLaw = 1 := by
  have := hσ.isProbabilityMeasure_suscLaw
  simp [cumSusc_zero]

private theorem SuscAdmissible.exp_le_one (hσ : M.SuscAdmissible) {x : ℝ} (hx : 0 ≤ x) (ω : Ω)
    {a : ℝ}
    (ha : 0 ≤ a) : exp (-(x * M.cumSusc ω a)) ≤ 1 :=
  exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hx (hσ.cumSusc_nonneg ω ha)))

private theorem SuscAdmissible.integral_exp_le_one (hσ : M.SuscAdmissible) {x : ℝ} (hx : 0 ≤ x)
    {a : ℝ} (ha : 0 ≤ a) : ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw ≤ 1 := by
  have := hσ.isProbabilityMeasure_suscLaw
  calc ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw ≤ ∫ _ : Ω, (1 : ℝ) ∂M.suscLaw :=
        integral_mono (hσ.integrable_exp x a) (integrable_const 1)
          fun ω => hσ.exp_le_one hx ω ha
    _ = 1 := by simp

private theorem SuscAdmissible.measurable_integral_exp (hσ : M.SuscAdmissible) (x : ℝ) :
    Measurable fun a => ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  exact (((hσ.measurable_expCum x).comp measurable_swap).stronglyMeasurable.integral_prod_right
    (f := fun (a : ℝ) (ω : Ω) => exp (-(x * M.cumSusc ω a))) (ν := M.suscLaw)).measurable

/-- `E[1 - e^{-x φ(T_V)}] = 1 - E[e^{-x φ(T_V)}]`, the second expectation taken first over `σ`. -/
private theorem infectBeforeDose_eq (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw) {x : ℝ}
    (hx : 0 ≤ x) :
    M.infectBeforeDose x =
      1 - ∫ t, (∫ ω, exp (-(x * M.cumSusc ω t)) ∂M.suscLaw) ∂M.vacLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  have hint : Integrable (fun p : Ω × ℝ => exp (-(x * M.cumSusc p.1 p.2)))
      (M.suscLaw.prod M.vacLaw) := by
    refine Integrable.of_bound (hσ.measurable_expCum x).aestronglyMeasurable 1 ?_
    filter_upwards [hν.ae_nonneg_prod M.suscLaw] with p hp
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact hσ.exp_le_one hx _ hp
  rw [infectBeforeDose, integral_sub (integrable_const 1) hint, integral_const, probReal_univ,
    one_smul, integral_prod_symm _ hint]

/-- The integrals of the susceptible profile `S(a) = c P(T_V > a) E[e^{-x φ(a)}]` for `x ≥ 0`:
it is integrable on `(0, ∞)` with `∫₀^∞ S = c E[∫₀^{T_V} e^{-x φ}]`, satisfies
`x ∫₀^∞ E_a[σ(a)] S(a) da = c E[1 - e^{-x φ(T_V)}]`, and has vaccination flux
`c E[e^{-x φ(T_V)}]`. -/
private theorem integral_susceptible (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw) {x : ℝ}
    (hx : 0 ≤ x) (c : ℝ) {S : ℝ → ℝ}
    (hS : ∀ a, 0 ≤ a → S a = c * M.vacSurv a * ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw) :
    IntegrableOn S (Ioi 0) ∧ ∫ a in Ioi 0, S a = c * M.meanExpBeforeDose x ∧
      x * ∫ a in Ioi 0, M.biasedSusc x a * S a = c * M.infectBeforeDose x ∧
      M.vaccinationFlux S = c * ∫ t, (∫ ω, exp (-(x * M.cumSusc ω t)) ∂M.suscLaw) ∂M.vacLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  have hSon : ∀ a ∈ Ioi (0 : ℝ),
      S a = c * M.vacSurv a * ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw :=
    fun a ha => hS a (le_of_lt ha)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (integrableOn_congr_fun hSon measurableSet_Ioi).2 ?_
    refine Integrable.mono' ((integral_vacSurv hν).1.const_mul |c|) ?_ ?_
    · exact (((measurable_const.mul (measurable_vacSurv hν)).mul
        (hσ.measurable_integral_exp x)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (vacSurv_nonneg a),
        Real.norm_of_nonneg (hσ.integral_exp_pos x a).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (vacSurv_nonneg a)
        (hσ.integral_exp_le_one hx (le_of_lt ha))) (abs_nonneg _)
  · rw [setIntegral_congr_fun measurableSet_Ioi hSon]
    simp_rw [mul_assoc]
    rw [integral_const_mul, meanExpBeforeDose]
    congr 1
    exact integral_vacSurv_mul hσ hν (hσ.measurable_expCum x)
      (fun ω a ha => by rw [abs_of_pos (exp_pos _)]; exact hσ.exp_le_one hx ω ha)
  · have hcongr : ∀ a ∈ Ioi (0 : ℝ), M.biasedSusc x a * S a =
        c * (M.vacSurv a * ∫ ω, M.susc ω a * exp (-(x * M.cumSusc ω a)) ∂M.suscLaw) := by
      intro a ha
      rw [hSon a ha, ← hσ.biasedSusc_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_vacSurv_mul hσ hν (G := fun ω a => M.susc ω a * exp (-(x * M.cumSusc ω a)))
        (hσ.measurable_suscExpCum x) (C := 1)
        (fun ω a ha => by
          rw [abs_of_nonneg (mul_nonneg (hσ.susc_nonneg ω a) (exp_pos _).le)]
          exact (mul_le_mul (hσ.susc_le_one ω a) (hσ.exp_le_one hx ω ha) (exp_pos _).le
            zero_le_one).trans_eq (one_mul 1)),
      infectBeforeDose, ← mul_assoc, mul_comm x c, mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [← hσ.integral_mul_susc_exp p.1 x p.2, intervalIntegral.integral_const_mul]
  · rw [vaccinationFlux, hazardIntegral, ← integral_mul_measureReal_Ioi_div hν.measure_singleton]
    refine integral_congr_ae (hν.ae_nonneg.mono fun a ha => ?_)
    simp only
    rw [hS a ha, vacSurv]

end Model

/-! ### Disease-free and endemic equilibria -/

namespace Model

variable {M : Model Θ Ω}

/-- **The disease-free equilibrium** (eq. (12) of the source). Under the standing hypotheses
`Admissible`, a pair of profiles `(I, S)` is an equilibrium with `I = 0` on `[0, ∞)` if and only
if, for every `a ≥ 0`, `I(a) = 0` and `S(a) = P(T_V > a) / E[T_V]`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 3.1, eq. (12). -/
theorem isEquilibrium_and_diseaseFree_iff (hM : M.Admissible) {I S : ℝ → ℝ} :
    (M.IsEquilibrium I S ∧ ∀ a, 0 ≤ a → I a = 0) ↔
      ∀ a, 0 ≤ a → I a = 0 ∧ S a = M.dfeSusceptible a := by
  have hσ := hM.suscAdmissible
  have hν := hM.vacAdmissible
  have hE := meanVacPeriod_pos hν
  have hI0 : (∀ a, 0 ≤ a → I a = 0) → ∀ a, 0 ≤ a → I a = 0 * M.infSurv a :=
    fun h a ha => by rw [h a ha, zero_mul]
  have hIint : (∀ a, 0 ≤ a → I a = 0) → ∫ a in Ioi 0, I a = 0 := fun h => by
    rw [setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => h a ha.le]
    simp
  constructor
  · rintro ⟨h, hI⟩
    have hΛ : M.forceOfInfection I = 0 := by
      rw [hM.forceOfInfection_eq (hI0 hI), zero_mul]
    have hS : ∀ a, 0 ≤ a → S a = S 0 * M.vacSurv a := fun a ha => by
      rw [h.susceptible_eq a ha, hΛ]
      simp
    have hmass := h.mass_eq_one
    rw [hIint hI, zero_add, setIntegral_congr_fun measurableSet_Ioi
      fun a (ha : 0 < a) => hS a ha.le, integral_const_mul, (integral_vacSurv hν).2] at hmass
    intro a ha
    refine ⟨hI a ha, ?_⟩
    rw [hS a ha, dfeSusceptible, eq_div_iff hE.ne', mul_comm (S 0), mul_assoc, hmass, mul_one]
  · intro h
    have hI : ∀ a, 0 ≤ a → I a = 0 := fun a ha => (h a ha).1
    have hS0 : S 0 = M.meanVacPeriod⁻¹ := by
      rw [(h 0 le_rfl).2, dfeSusceptible, vacSurv_zero hν, one_div]
    have hΛ : M.forceOfInfection I = 0 := by
      rw [hM.forceOfInfection_eq (hI0 hI), zero_mul]
    have hone : ∀ a, ∫ ω, exp (-(0 * M.cumSusc ω a)) ∂M.suscLaw = 1 := fun a => by
      have := hσ.isProbabilityMeasure_suscLaw
      simp
    have hSform : ∀ a, 0 ≤ a → S a = M.meanVacPeriod⁻¹ * M.vacSurv a *
        ∫ ω, exp (-(0 * M.cumSusc ω a)) ∂M.suscLaw := fun a ha => by
      rw [(h a ha).2, dfeSusceptible, hone, mul_one, div_eq_mul_inv, mul_comm]
    have hSint := integral_susceptible hσ hν le_rfl _ hSform
    refine ⟨⟨by rw [hI 0 le_rfl], ?_, fun a ha => by rw [hI a ha, hI 0 le_rfl, zero_mul], ?_, ?_,
      ?_, ?_, hSint.1, ?_⟩, hI⟩
    · rw [hS0]
      exact inv_nonneg.2 hE.le
    · intro a ha
      rw [hΛ, zero_mul, neg_zero, exp_zero, mul_one, hS0, (h a ha).2, dfeSusceptible]
      ring
    · rw [hI 0 le_rfl, hΛ, zero_mul]
    · have := hσ.isProbabilityMeasure_suscLaw
      have := hν.isProbabilityMeasure
      rw [hM.recoveryFlux_eq (hI0 hI), vaccinationFlux, hazardIntegral, hS0, zero_add]
      have h4 := hSint.2.2.2
      simp only [zero_mul, neg_zero, exp_zero, integral_const, probReal_univ, smul_eq_mul,
        mul_one] at h4
      rw [vaccinationFlux, hazardIntegral] at h4
      exact h4.symm
    · refine (integrableOn_congr_fun (fun a (ha : a ∈ Ioi (0 : ℝ)) => hI a (le_of_lt ha))
        measurableSet_Ioi).2 ?_
      exact integrableOn_zero
    · rw [hIint hI, zero_add, setIntegral_congr_fun measurableSet_Ioi
        fun a (ha : 0 < a) => (h a ha.le).2]
      simp only [dfeSusceptible, div_eq_mul_inv]
      rw [integral_mul_const, (integral_vacSurv hν).2, mul_inv_cancel₀ hE.ne']

end Model

namespace Model

variable {M : Model Θ Ω}

private theorem SuscAdmissible.integrable_cumSusc (hσ : M.SuscAdmissible) {ν : Measure ℝ}
    (hν : VacAdmissible ν) :
    Integrable (fun p : Ω × ℝ => M.cumSusc p.1 p.2) (M.suscLaw.prod ν) := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  refine Integrable.mono' (hν.integrable_id.abs.comp_snd M.suscLaw)
    hσ.measurable_cumSusc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  exact hσ.abs_cumSusc_le p.1 p.2

private theorem meanExpBeforeDose_nonneg (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw)
    {x : ℝ} :
    0 ≤ M.meanExpBeforeDose x := by
  have := hσ.isProbabilityMeasure_suscLaw
  refine integral_nonneg_of_ae ((hν.ae_nonneg_prod M.suscLaw).mono fun p hp => ?_)
  exact intervalIntegral.integral_nonneg hp fun a _ => (exp_pos _).le

/-- For `x > 0`, `E[1 - e^{-x φ(T_V)}] > 0` exactly when the stationary mean susceptibility is
positive. -/
private theorem stationarySusc_pos_iff (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw) {x : ℝ}
    (hx : 0 < x) : 0 < M.stationarySusc ↔ 0 < M.infectBeforeDose x := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  have hE := meanVacPeriod_pos hν
  have hnn := hν.ae_nonneg_prod M.suscLaw
  have hφ : 0 ≤ᵐ[M.suscLaw.prod M.vacLaw] fun p => M.cumSusc p.1 p.2 :=
    hnn.mono fun p hp => hσ.cumSusc_nonneg p.1 hp
  have hint : Integrable (fun p : Ω × ℝ => 1 - exp (-(x * M.cumSusc p.1 p.2)))
      (M.suscLaw.prod M.vacLaw) := by
    refine Integrable.of_bound ((hσ.measurable_expCum x).const_sub 1).aestronglyMeasurable 1 ?_
    filter_upwards [hnn] with p hp
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hσ.exp_le_one hx.le _ hp))]
    linarith [exp_pos (-(x * M.cumSusc p.1 p.2))]
  have hnn2 : 0 ≤ᵐ[M.suscLaw.prod M.vacLaw] fun p => 1 - exp (-(x * M.cumSusc p.1 p.2)) :=
    hnn.mono fun p hp => sub_nonneg.2 (hσ.exp_le_one hx.le _ hp)
  have hsupp : (Function.support fun p : Ω × ℝ => 1 - exp (-(x * M.cumSusc p.1 p.2))) =
      Function.support fun p : Ω × ℝ => M.cumSusc p.1 p.2 := by
    ext p
    simp only [Function.mem_support, ne_eq, sub_eq_zero]
    constructor
    · intro h h0
      exact h (by rw [h0, mul_zero, neg_zero, exp_zero])
    · intro h h1
      have := exp_eq_one_iff _ |>.1 h1.symm
      exact h (by simpa [hx.ne'] using this)
  rw [stationarySusc, div_pos_iff_of_pos_right hE, infectBeforeDose,
    integral_pos_iff_support_of_nonneg_ae hφ (hσ.integrable_cumSusc hν),
    integral_pos_iff_support_of_nonneg_ae hnn2 hint, hsupp]

/-- **Endemic equilibria give roots of the endemic function** (Proposition 3 of the source,
first half). Under the standing hypotheses `Admissible`, an endemic equilibrium `(I, S)` has a
force of infection `x = Λ` with `x > 0` and `F_e(x) = R₀`, and for every `a ≥ 0`,
`I(a) = endemicInfected x a` and `S(a) = endemicSusceptible x a`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 3. -/
theorem IsEndemicEquilibrium.endemicFunction_eq (hM : M.Admissible) {I S : ℝ → ℝ}
    (h : M.IsEndemicEquilibrium I S) :
    0 < M.forceOfInfection I ∧ M.endemicFunction (M.forceOfInfection I) = M.R0 ∧
      ∀ a, 0 ≤ a → I a = M.endemicInfected (M.forceOfInfection I) a ∧
        S a = M.endemicSusceptible (M.forceOfInfection I) a := by
  obtain ⟨h, hI0⟩ := h
  have hσ := hM.suscAdmissible
  have hν := hM.vacAdmissible
  set Λ := M.forceOfInfection I with hΛdef
  have hΛ : Λ = I 0 * M.R0 := hM.forceOfInfection_eq h.infected_eq
  have hΛnn : 0 ≤ Λ := hΛ ▸ mul_nonneg hI0.le hM.R0_nonneg
  have hS : ∀ a, 0 ≤ a → S a = S 0 * M.vacSurv a *
      ∫ ω, exp (-(Λ * M.cumSusc ω a)) ∂M.suscLaw := fun a ha => by
    rw [h.susceptible_eq a ha, hσ.exp_neg_integral_biasedSusc Λ ha]
  obtain ⟨-, hSint, hSbd, -⟩ := integral_susceptible hσ hν hΛnn (S 0) hS
  have hbd : I 0 = S 0 * M.infectBeforeDose Λ := by
    rw [← hSbd]
    exact h.infected_boundary
  have hR0 : 0 < M.R0 := by
    rcases hM.R0_nonneg.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have : Λ = 0 := by rw [hΛ, ← heq, mul_zero]
      have := h.infected_boundary
      rw [← hΛdef, ‹Λ = 0›, zero_mul] at this
      exact hI0.ne' this
  have hΛpos : 0 < Λ := hΛ ▸ mul_pos hI0 hR0
  have hC : 0 < M.infectBeforeDose Λ := by
    have h1 : 0 < S 0 * M.infectBeforeDose Λ := hbd ▸ hI0
    exact pos_of_mul_pos_right h1 h.susceptible_zero_nonneg
  have hS0 : S 0 = I 0 / M.infectBeforeDose Λ := by
    rw [hbd, mul_div_cancel_right₀ _ hC.ne']
  have hmass := h.mass_eq_one
  rw [setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => h.infected_eq a ha.le,
    integral_const_mul, hM.integral_infSurv.2, hSint] at hmass
  refine ⟨hΛpos, ?_, fun a ha => ⟨?_, ?_⟩⟩
  · rw [hS0] at hmass
    have key : ∀ y A Cc : ℝ, y = I 0 * M.R0 → Cc ≠ 0 →
        I 0 * M.meanInfPeriod + I 0 / Cc * A = 1 → y * M.meanInfPeriod + y * A / Cc = M.R0 := by
      intro y A Cc hy _ hm
      subst hy
      calc I 0 * M.R0 * M.meanInfPeriod + I 0 * M.R0 * A / Cc
          = M.R0 * (I 0 * M.meanInfPeriod + I 0 / Cc * A) := by ring
        _ = M.R0 := by rw [hm, mul_one]
    exact key Λ _ _ hΛ hC.ne' hmass
  · have hq : Λ / M.R0 = I 0 := by rw [hΛ, mul_div_cancel_right₀ _ hR0.ne']
    rw [h.infected_eq a ha, endemicInfected, hq]
  · have hq : Λ / M.R0 = I 0 := by rw [hΛ, mul_div_cancel_right₀ _ hR0.ne']
    rw [hS a ha, endemicSusceptible, hS0, hq]

/-- **Roots of the endemic function give endemic equilibria** (Proposition 3 of the source,
second half). Under the standing hypotheses `Admissible`, if `Σ > 0`, `x > 0` and
`F_e(x) = R₀`, then `(endemicInfected x, endemicSusceptible x)` is an endemic equilibrium with
force of infection `x`. The hypothesis `Σ > 0` is derived: when `Σ = 0` the source's denominator
`E[1 - e^{-x φ(T_V)}]` vanishes.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 3. -/
theorem isEndemicEquilibrium_endemic (hM : M.Admissible) (hsusc : 0 < M.stationarySusc) {x : ℝ}
    (hx : 0 < x) (hF : M.endemicFunction x = M.R0) :
    M.IsEndemicEquilibrium (M.endemicInfected x) (M.endemicSusceptible x) ∧
      M.forceOfInfection (M.endemicInfected x) = x := by
  have hσ := hM.suscAdmissible
  have hν := hM.vacAdmissible
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  have hC := (stationarySusc_pos_iff hσ hν hx).1 hsusc
  have hEI := hM.meanInfPeriod_pos
  have hR0 : 0 < M.R0 := by
    rw [← hF, endemicFunction]
    have h1 : 0 < x * M.meanInfPeriod := mul_pos hx hEI
    have h2 : 0 ≤ x * M.meanExpBeforeDose x / M.infectBeforeDose x :=
      div_nonneg (mul_nonneg hx.le (meanExpBeforeDose_nonneg hσ hν)) hC.le
    linarith
  set I := M.endemicInfected x with hIdef
  set S := M.endemicSusceptible x with hSdef
  have hI : ∀ a, 0 ≤ a → I a = x / M.R0 * M.infSurv a := fun a _ => rfl
  have hI0 : I 0 = x / M.R0 := by rw [hI 0 le_rfl, hM.infSurv_zero, mul_one]
  have hΛ : M.forceOfInfection I = x := by
    rw [hM.forceOfInfection_eq hI, div_mul_cancel₀ _ hR0.ne']
  set c := x / M.R0 / M.infectBeforeDose x with hc
  have hS : ∀ a, 0 ≤ a → S a = c * M.vacSurv a *
      ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw := fun a _ => rfl
  have hS0 : S 0 = c := by
    rw [hS 0 le_rfl, vacSurv_zero hν, hσ.integral_exp_zero, mul_one, mul_one]
  obtain ⟨hSi, hSint, hSbd, hSflux⟩ := integral_susceptible hσ hν hx.le c hS
  have hpos : 0 < I 0 := hI0 ▸ div_pos hx hR0
  refine ⟨⟨⟨hpos.le, hS0 ▸ div_nonneg (div_nonneg hx.le hR0.le) hC.le,
    fun a ha => by rw [hI a ha, hI0], fun a ha => ?_, ?_, ?_, ?_, hSi, ?_⟩, hpos⟩, hΛ⟩
  · rw [hΛ, hσ.exp_neg_integral_biasedSusc x ha, hS0, hS a ha]
  · rw [hΛ, hSbd, hI0, hc, div_mul_cancel₀ _ hC.ne']
  · rw [hM.recoveryFlux_eq hI, hSflux, hS0, hc]
    rw [infectBeforeDose_eq hσ hν hx.le] at hC ⊢
    field_simp
    ring
  · exact (hM.integral_infSurv.1.const_mul (x / M.R0))
  · have hIi : (∫ a in Ioi 0, I a) = x / M.R0 * M.meanInfPeriod := by
      rw [← hM.integral_infSurv.2, ← integral_const_mul]
      rfl
    rw [hIi, hSint, hc]
    rw [endemicFunction] at hF
    calc x / M.R0 * M.meanInfPeriod + x / M.R0 / M.infectBeforeDose x * M.meanExpBeforeDose x
        = (x * M.meanInfPeriod + x * M.meanExpBeforeDose x / M.infectBeforeDose x) / M.R0 := by
          ring
      _ = 1 := by rw [hF, div_self hR0.ne']

end Model

/-! ### The threshold `R₀ Σ > 1` -/

namespace Model

variable {M : Model Θ Ω}

private theorem measurable_intervalIntegral_snd {G : Ω → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G))
    (hc : ∀ ω, Continuous (G ω)) :
    Measurable fun p : Ω × ℝ => ∫ a in (0 : ℝ)..p.2, G p.1 a := by
  have hs : StronglyMeasurable (Function.uncurry G) := hG.stronglyMeasurable
  have hleft : ∀ t : ℝ, Measurable fun ω => ∫ a in (0 : ℝ)..t, G ω a := fun t =>
    (hs.integral_prod_right (ν := volume.restrict (Ioc 0 t))).measurable.sub
      (hs.integral_prod_right (ν := volume.restrict (Ioc t 0))).measurable
  have h : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) => ∫ a in (0 : ℝ)..t, G ω a) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => intervalIntegral.continuous_primitive
        (fun a b => (hc ω).intervalIntegrable a b) 0) hleft
  exact h.comp measurable_swap

private theorem continuousOn_meanExpBeforeDose (hσ : M.SuscAdmissible)
    (hν : VacAdmissible M.vacLaw) :
    ContinuousOn M.meanExpBeforeDose (Ici 0) := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  refine continuousOn_of_dominated (bound := fun p => |p.2|) (fun x _ => ?_) (fun x hx => ?_)
    (hν.integrable_id.abs.comp_snd M.suscLaw) (ae_of_all _ fun p => ?_)
  · refine (measurable_intervalIntegral_snd (G := fun ω a => exp (-(x * M.cumSusc ω a)))
      (hσ.measurable_expCum x) fun ω => ?_).aestronglyMeasurable
    have hc := hσ.continuous_cumSusc ω
    fun_prop
  · filter_upwards [hν.ae_nonneg_prod M.suscLaw] with p hp
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := p.2) (C := 1)
      (f := fun a => exp (-(x * M.cumSusc p.1 a))) fun a ha => by
        rw [uIoc_of_le hp] at ha
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact hσ.exp_le_one hx p.1 (le_of_lt ha.1)
    simpa using h
  · refine Continuous.continuousOn ?_
    have hc := hσ.continuous_cumSusc p.1
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x a => exp (-(x * M.cumSusc p.1 a))) (by fun_prop) 0 p.2

private theorem meanExpBeforeDose_zero (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw) :
    M.meanExpBeforeDose 0 = M.meanVacPeriod := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  simp only [meanExpBeforeDose, zero_mul, neg_zero, exp_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]
  have h := integral_prod (μ := M.suscLaw) (ν := M.vacLaw) (fun p : Ω × ℝ => p.2)
    (hν.integrable_id.comp_snd M.suscLaw)
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [meanVacPeriod]
  exact h

private theorem continuousOn_infectBeforeDose (hσ : M.SuscAdmissible)
    (hν : VacAdmissible M.vacLaw) :
    ContinuousOn M.infectBeforeDose (Ici 0) := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun x _ => ?_) (fun x hx => ?_)
    (integrable_const 1) (ae_of_all _ fun p => ?_)
  · exact ((hσ.measurable_expCum x).const_sub 1).aestronglyMeasurable
  · filter_upwards [hν.ae_nonneg_prod M.suscLaw] with p hp
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hσ.exp_le_one hx p.1 hp))]
    linarith [exp_pos (-(x * M.cumSusc p.1 p.2))]
  · exact Continuous.continuousOn (by fun_prop)

private theorem tendsto_infectBeforeDose_div (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw) :
    Tendsto (fun x => M.infectBeforeDose x / x) (𝓝[>] 0)
      (𝓝 (∫ p, M.cumSusc p.1 p.2 ∂(M.suscLaw.prod M.vacLaw))) := by
  have := hσ.isProbabilityMeasure_suscLaw
  have := hν.isProbabilityMeasure
  have h := tendsto_integral_filter_of_dominated_convergence (μ := M.suscLaw.prod M.vacLaw)
    (l := 𝓝[>] (0 : ℝ)) (F := fun x p => (1 - exp (-(x * M.cumSusc p.1 p.2))) / x)
    (f := fun p => M.cumSusc p.1 p.2) (fun p => |p.2|)
    (Eventually.of_forall fun x =>
      (((hσ.measurable_expCum x).const_sub 1).div_const x).aestronglyMeasurable) ?_
    (hν.integrable_id.abs.comp_snd M.suscLaw) ?_
  · refine h.congr' ?_
    filter_upwards with x
    simp only [infectBeforeDose]
    rw [integral_div]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    filter_upwards [hν.ae_nonneg_prod M.suscLaw] with p hp
    have hφ := hσ.cumSusc_nonneg p.1 hp
    have h1 : 0 ≤ 1 - exp (-(x * M.cumSusc p.1 p.2)) :=
      sub_nonneg.2 (hσ.exp_le_one hx.le p.1 hp)
    have h2 : 1 - exp (-(x * M.cumSusc p.1 p.2)) ≤ x * M.cumSusc p.1 p.2 := by
      linarith [add_one_le_exp (-(x * M.cumSusc p.1 p.2))]
    rw [Real.norm_of_nonneg (div_nonneg h1 hx.le), div_le_iff₀ hx]
    calc 1 - exp (-(x * M.cumSusc p.1 p.2)) ≤ x * M.cumSusc p.1 p.2 := h2
      _ ≤ |p.2| * x := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hσ.cumSusc_le p.1 hp).trans (le_abs_self _)) hx.le
  · refine ae_of_all _ fun p => ?_
    have hd : HasDerivAt (fun x : ℝ => 1 - exp (-(x * M.cumSusc p.1 p.2)))
        (M.cumSusc p.1 p.2) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => -(x * M.cumSusc p.1 p.2)) (-M.cumSusc p.1 p.2) 0 := by
        convert (hasDerivAt_id (0 : ℝ)).const_mul (-M.cumSusc p.1 p.2) using 1
        · ext y
          simp only [id]
          ring
        · ring
      have h2 := h1.exp.const_sub 1
      convert h2 using 1
      simp
    have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
    refine (tendsto_nhdsWithin_mono_left (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
      fun x (hx : 0 < x) => ne_of_gt hx) hs).congr' ?_
    filter_upwards with x
    simp [div_eq_inv_mul]

/-- **The endemic threshold** `1 / Σ = lim_{x ↓ 0} F_e(x)` (Section 3.2 of the source). Under
the standing hypotheses `Admissible`, if `Σ > 0`, then `F_e(x) → Σ⁻¹` as `x ↓ 0`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 3.2. -/
theorem tendsto_endemicFunction (hM : M.Admissible) (hsusc : 0 < M.stationarySusc) :
    Tendsto M.endemicFunction (𝓝[>] 0) (𝓝 M.stationarySusc⁻¹) := by
  have hσ := hM.suscAdmissible
  have hν := hM.vacAdmissible
  have hE := meanVacPeriod_pos hν
  set N := ∫ p, M.cumSusc p.1 p.2 ∂(M.suscLaw.prod M.vacLaw) with hN
  have hNpos : 0 < N := by
    have : M.stationarySusc = N / M.meanVacPeriod := rfl
    rw [this] at hsusc
    exact (div_pos_iff_of_pos_right hE).1 hsusc
  have hA : Tendsto M.meanExpBeforeDose (𝓝[>] 0) (𝓝 M.meanVacPeriod) := by
    have h : Tendsto M.meanExpBeforeDose (𝓝[Ici 0] 0) (𝓝 (M.meanExpBeforeDose 0)) :=
      (continuousOn_meanExpBeforeDose hσ hν) 0 (Set.mem_Ici.2 le_rfl)
    rw [meanExpBeforeDose_zero hσ hν] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlin : Tendsto (fun x : ℝ => x * M.meanInfPeriod) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => x * M.meanInfPeriod) (𝓝 0) (𝓝 (0 * M.meanInfPeriod)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := hlin.add (hA.div (tendsto_infectBeforeDose_div hσ hν) hNpos.ne')
  have heq : M.stationarySusc⁻¹ = 0 + M.meanVacPeriod / N := by
    rw [zero_add, show M.stationarySusc = N / M.meanVacPeriod from rfl, inv_div]
  rw [heq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Pi.div_apply]
  rw [endemicFunction]
  by_cases hC : M.infectBeforeDose x = 0
  · simp [hC]
  · field_simp

/-- Under the standing hypotheses `Admissible`, if `Σ > 0`, the endemic function is continuous
on `(0, ∞)`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 3.2. -/
theorem continuousOn_endemicFunction (hM : M.Admissible) (hsusc : 0 < M.stationarySusc) :
    ContinuousOn M.endemicFunction (Ioi 0) := by
  have hσ := hM.suscAdmissible
  have hν := hM.vacAdmissible
  refine (continuousOn_id.mul continuousOn_const).add ?_
  refine (continuousOn_id.mul ((continuousOn_meanExpBeforeDose hσ hν).mono
    Ioi_subset_Ici_self)).div ((continuousOn_infectBeforeDose hσ hν).mono Ioi_subset_Ici_self)
    fun x hx => ((stationarySusc_pos_iff hσ hν hx).1 hsusc).ne'

/-- **Existence above the threshold** (Section 3.2 of the source). Under the standing
hypotheses `Admissible`, if `R₀ Σ > 1`, an endemic equilibrium exists.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 3.2. -/
theorem exists_isEndemicEquilibrium (hM : M.Admissible) (h : 1 < M.R0 * M.stationarySusc) :
    ∃ I S, M.IsEndemicEquilibrium I S := by
  have hσ := hM.suscAdmissible
  have hν := hM.vacAdmissible
  have hR0 := hM.R0_nonneg
  have hsusc : 0 < M.stationarySusc := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hR0pos : 0 < M.R0 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hlt : M.stationarySusc⁻¹ < M.R0 := by
    rw [inv_lt_iff_one_lt_mul₀ hsusc]
    linarith [mul_comm M.R0 M.stationarySusc]
  -- a small `x₀` with `F_e(x₀) < R₀`
  obtain ⟨x₀, hx₀, hF₀⟩ : ∃ x₀, 0 < x₀ ∧ M.endemicFunction x₀ < M.R0 := by
    have := ((tendsto_endemicFunction hM hsusc).eventually (gt_mem_nhds hlt)).and
      self_mem_nhdsWithin
    obtain ⟨x, hx1, hx2⟩ := this.exists
    exact ⟨x, hx2, hx1⟩
  -- a large `x₁` with `F_e(x₁) > R₀`
  have hEI := hM.meanInfPeriod_pos
  set x₁ := max x₀ (M.R0 / M.meanInfPeriod + 1) with hx₁
  have hx₁pos : 0 < x₁ := lt_of_lt_of_le hx₀ (le_max_left _ _)
  have hF₁ : M.R0 ≤ M.endemicFunction x₁ := by
    have hC := (stationarySusc_pos_iff hσ hν hx₁pos).1 hsusc
    have h2 : 0 ≤ x₁ * M.meanExpBeforeDose x₁ / M.infectBeforeDose x₁ :=
      div_nonneg (mul_nonneg hx₁pos.le (meanExpBeforeDose_nonneg hσ hν)) hC.le
    have h3 : M.R0 ≤ x₁ * M.meanInfPeriod := by
      have : M.R0 / M.meanInfPeriod ≤ x₁ := (le_add_of_nonneg_right zero_le_one).trans
        (le_max_right _ _)
      rwa [div_le_iff₀ hEI] at this
    rw [endemicFunction]
    linarith
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc (le_max_left x₀ _)
    ((continuousOn_endemicFunction hM hsusc).mono fun y hy => lt_of_lt_of_le hx₀ hy.1)
    ⟨hF₀.le, hF₁⟩
  exact ⟨_, _, (isEndemicEquilibrium_endemic hM hsusc (lt_of_lt_of_le hx₀ hx.1) hFx).1⟩

end Model

/-! ### Monotonicity of the endemic function -/

namespace Model

variable {M : Model Θ Ω}

private theorem integrable_weighted (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw)
    {G : Ω → ℝ → ℝ} (hG : Measurable (Function.uncurry G)) {C : ℝ}
    (hC : ∀ ω a, 0 ≤ a → |G ω a| ≤ C) :
    Integrable (fun p : Ω × ℝ => M.vacSurv p.2 * G p.1 p.2)
      (M.suscLaw.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have := hσ.isProbabilityMeasure_suscLaw
  have hw := ((integral_vacSurv hν).1.const_mul C).comp_snd M.suscLaw
  refine Integrable.mono' hw (((measurable_vacSurv hν).comp measurable_snd).mul
    hG).aestronglyMeasurable ?_
  have hpos : ∀ᵐ p ∂(M.suscLaw.prod (volume.restrict (Ioi (0 : ℝ)))), 0 < p.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
    exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi
  filter_upwards [hpos] with p hp
  rw [norm_mul, Real.norm_of_nonneg (vacSurv_nonneg _), Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC p.1 p.2 hp.le) (vacSurv_nonneg _)

private theorem integral_weighted (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw)
    {G : Ω → ℝ → ℝ} (hG : Measurable (Function.uncurry G)) {C : ℝ}
    (hC : ∀ ω a, 0 ≤ a → |G ω a| ≤ C) :
    ∫ p, M.vacSurv p.2 * G p.1 p.2 ∂(M.suscLaw.prod (volume.restrict (Ioi (0 : ℝ)))) =
      ∫ a in Ioi 0, M.vacSurv a * ∫ ω, G ω a ∂M.suscLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  rw [integral_prod_symm _ (integrable_weighted hσ hν hG hC)]
  simp_rw [integral_const_mul]

private theorem integral_weighted_exp (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw) {x : ℝ}
    (hx : 0 ≤ x) :
    ∫ p, M.vacSurv p.2 * exp (-(x * M.cumSusc p.1 p.2))
        ∂(M.suscLaw.prod (volume.restrict (Ioi (0 : ℝ)))) =
      M.meanExpBeforeDose x := by
  have hb1 : ∀ ω a, 0 ≤ a → |exp (-(x * M.cumSusc ω a))| ≤ 1 := fun ω a ha => by
    rw [abs_of_pos (exp_pos _)]
    exact hσ.exp_le_one hx ω ha
  rw [integral_weighted hσ hν (G := fun ω a => exp (-(x * M.cumSusc ω a)))
      (hσ.measurable_expCum x) hb1]
  have hS := integral_susceptible hσ hν hx 1
    (S := fun a => 1 * M.vacSurv a * ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw)
    fun _ _ => rfl
  simpa only [one_mul] using hS.2.1

private theorem mul_integral_weighted_suscExp (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw)
    {x : ℝ} (hx : 0 ≤ x) :
    x * ∫ p, M.vacSurv p.2 * (M.susc p.1 p.2 * exp (-(x * M.cumSusc p.1 p.2)))
        ∂(M.suscLaw.prod (volume.restrict (Ioi (0 : ℝ)))) =
      M.infectBeforeDose x := by
  have hb2 : ∀ ω a, 0 ≤ a → |M.susc ω a * exp (-(x * M.cumSusc ω a))| ≤ 1 := fun ω a ha => by
    rw [abs_of_nonneg (mul_nonneg (hσ.susc_nonneg ω a) (exp_pos _).le)]
    exact (mul_le_mul (hσ.susc_le_one ω a) (hσ.exp_le_one hx ω ha) (exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  rw [integral_weighted hσ hν (G := fun ω a => M.susc ω a * exp (-(x * M.cumSusc ω a)))
      (hσ.measurable_suscExpCum x) hb2]
  have hS := integral_susceptible hσ hν hx 1
    (S := fun a => 1 * M.vacSurv a * ∫ ω, exp (-(x * M.cumSusc ω a)) ∂M.suscLaw)
    fun _ _ => rfl
  have h3 := hS.2.2.1
  simp only [one_mul] at h3
  rw [← h3]
  congr 2
  ext a
  rw [← hσ.biasedSusc_mul]
  ring

/-- `F_e(x) = x E[T_I] + A(x) / B(x)` with `A(x) = ∫₀^∞ P(T_V > a) E[e^{-x φ(a)}] da` and
`B(x) = ∫₀^∞ P(T_V > a) E[σ(a) e^{-x φ(a)}] da` (eq. (19) of the source), for `x > 0`, both
written as integrals against the product of the susceptibility law and Lebesgue measure on
`(0, ∞)`. -/
private theorem endemicFunction_eq_ratio (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw)
    {x : ℝ}
    (hx : 0 < x) :
    M.endemicFunction x = x * M.meanInfPeriod +
      (∫ p, M.vacSurv p.2 * exp (-(x * M.cumSusc p.1 p.2))
          ∂(M.suscLaw.prod (volume.restrict (Ioi (0 : ℝ))))) /
        ∫ p, M.vacSurv p.2 * (M.susc p.1 p.2 * exp (-(x * M.cumSusc p.1 p.2)))
          ∂(M.suscLaw.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [endemicFunction, integral_weighted_exp hσ hν hx.le, ← mul_integral_weighted_suscExp hσ hν
    hx.le, mul_div_mul_left _ _ hx.ne']

/-- The pointwise inequality behind the monotonicity of `A/B`: for comonotone curves and
`x < y`, `(σ_q - σ_p)(e^{-x φ_p - y φ_q} - e^{-y φ_p - x φ_q}) ≤ 0`. -/
private theorem comonotone_term_nonpos (hc : M.Comonotone) {x y : ℝ} (hxy : x < y) {ω ω' : Ω}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (M.susc ω' b - M.susc ω a) *
      (exp (-(x * M.cumSusc ω a)) * exp (-(y * M.cumSusc ω' b)) -
        exp (-(y * M.cumSusc ω a)) * exp (-(x * M.cumSusc ω' b))) ≤ 0 := by
  simp only [← exp_add]
  rcases lt_trichotomy (M.cumSusc ω' b) (M.cumSusc ω a) with h | h | h
  · refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hc ω ω' a b ha hb h)) ?_
    refine sub_nonneg.2 (exp_le_exp.2 ?_)
    nlinarith
  · rw [h, add_comm (-(x * M.cumSusc ω a)), sub_self, mul_zero]
  · refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hc ω' ω b a hb ha h)) ?_
    refine sub_nonpos.2 (exp_le_exp.2 ?_)
    nlinarith

/-- **The endemic function is increasing for comonotone curves.** Under the standing
hypotheses `Admissible`, if the susceptibility curves are comonotone, then `F_e` is strictly
increasing on `(0, ∞)`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 4. -/
theorem strictMonoOn_endemicFunction (hM : M.Admissible) (hc : M.Comonotone) :
    StrictMonoOn M.endemicFunction (Ioi 0) := by
  have hσ := hM.suscAdmissible
  have hν := hM.vacAdmissible
  have := hσ.isProbabilityMeasure_suscLaw
  have hEI := hM.meanInfPeriod_pos
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  set μw := M.suscLaw.prod (volume.restrict (Ioi (0 : ℝ))) with hμw
  rw [endemicFunction_eq_ratio hσ hν hx, endemicFunction_eq_ratio hσ hν hy]
  set A : ℝ → ℝ := fun z => ∫ p, M.vacSurv p.2 * exp (-(z * M.cumSusc p.1 p.2)) ∂μw
    with hA
  set B : ℝ → ℝ := fun z =>
    ∫ p, M.vacSurv p.2 * (M.susc p.1 p.2 * exp (-(z * M.cumSusc p.1 p.2))) ∂μw with hB
  change x * M.meanInfPeriod + A x / B x < y * M.meanInfPeriod + A y / B y
  have hlin : x * M.meanInfPeriod < y * M.meanInfPeriod := mul_lt_mul_of_pos_right hxy hEI
  -- the cross inequality `A x B y ≤ A y B x`
  have hint : ∀ z, 0 ≤ z → Integrable (fun p : Ω × ℝ => M.vacSurv p.2 *
      exp (-(z * M.cumSusc p.1 p.2))) μw := fun z hz =>
    integrable_weighted hσ hν (G := fun ω a => exp (-(z * M.cumSusc ω a)))
      (hσ.measurable_expCum z) (C := 1) fun ω a ha => by
        rw [abs_of_pos (exp_pos _)]
        exact hσ.exp_le_one hz ω ha
  have hintB : ∀ z, 0 ≤ z → Integrable (fun p : Ω × ℝ => M.vacSurv p.2 *
      (M.susc p.1 p.2 * exp (-(z * M.cumSusc p.1 p.2)))) μw := fun z hz =>
    integrable_weighted hσ hν (G := fun ω a => M.susc ω a * exp (-(z * M.cumSusc ω a)))
      (hσ.measurable_suscExpCum z) (C := 1) fun ω a ha => by
        rw [abs_of_nonneg (mul_nonneg (hσ.susc_nonneg ω a) (exp_pos _).le)]
        exact (mul_le_mul (hσ.susc_le_one ω a) (hσ.exp_le_one hz ω ha) (exp_pos _).le
          zero_le_one).trans_eq (one_mul 1)
  set K : (Ω × ℝ) × (Ω × ℝ) → ℝ := fun q =>
    M.vacSurv q.1.2 * exp (-(x * M.cumSusc q.1.1 q.1.2)) *
        (M.vacSurv q.2.2 * (M.susc q.2.1 q.2.2 * exp (-(y * M.cumSusc q.2.1 q.2.2)))) -
      M.vacSurv q.1.2 * exp (-(y * M.cumSusc q.1.1 q.1.2)) *
        (M.vacSurv q.2.2 * (M.susc q.2.1 q.2.2 * exp (-(x * M.cumSusc q.2.1 q.2.2))))
    with hK
  have hKi : Integrable K (μw.prod μw) :=
    ((hint x hx.le).mul_prod (hintB y hy.le)).sub ((hint y hy.le).mul_prod (hintB x hx.le))
  have hKint : ∫ q, K q ∂(μw.prod μw) = A x * B y - A y * B x := by
    have e1 : ∫ q : (Ω × ℝ) × (Ω × ℝ), M.vacSurv q.1.2 * exp (-(x * M.cumSusc q.1.1 q.1.2)) *
        (M.vacSurv q.2.2 * (M.susc q.2.1 q.2.2 * exp (-(y * M.cumSusc q.2.1 q.2.2))))
          ∂(μw.prod μw) = A x * B y :=
      integral_prod_mul (fun p : Ω × ℝ => M.vacSurv p.2 * exp (-(x * M.cumSusc p.1 p.2)))
        (fun p : Ω × ℝ => M.vacSurv p.2 * (M.susc p.1 p.2 * exp (-(y * M.cumSusc p.1 p.2))))
    have e2 : ∫ q : (Ω × ℝ) × (Ω × ℝ), M.vacSurv q.1.2 * exp (-(y * M.cumSusc q.1.1 q.1.2)) *
        (M.vacSurv q.2.2 * (M.susc q.2.1 q.2.2 * exp (-(x * M.cumSusc q.2.1 q.2.2))))
          ∂(μw.prod μw) = A y * B x :=
      integral_prod_mul (fun p : Ω × ℝ => M.vacSurv p.2 * exp (-(y * M.cumSusc p.1 p.2)))
        (fun p : Ω × ℝ => M.vacSurv p.2 * (M.susc p.1 p.2 * exp (-(x * M.cumSusc p.1 p.2))))
    rw [integral_sub ((hint x hx.le).mul_prod (hintB y hy.le))
      ((hint y hy.le).mul_prod (hintB x hx.le)), e1, e2]
  have hswap : ∫ q, K q.swap ∂(μw.prod μw) = ∫ q, K q ∂(μw.prod μw) :=
    integral_prod_swap K
  have hpos : ∀ᵐ q ∂(μw.prod μw), 0 < q.1.2 ∧ 0 < q.2.2 := by
    have h1 : ∀ᵐ p ∂μw, 0 < p.2 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
      exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi
    exact (Measure.quasiMeasurePreserving_fst.ae h1).and
      (Measure.quasiMeasurePreserving_snd.ae h1)
  have hsum : ∫ q, (K q + K q.swap) ∂(μw.prod μw) ≤ 0 := by
    refine integral_nonpos_of_ae (hpos.mono fun q hq => ?_)
    have h := comonotone_term_nonpos (M := M) hc hxy (ω := q.1.1) (ω' := q.2.1)
      hq.1.le hq.2.le
    have hw : 0 ≤ M.vacSurv q.1.2 * M.vacSurv q.2.2 :=
      mul_nonneg (vacSurv_nonneg _) (vacSurv_nonneg _)
    have : K q + K q.swap = M.vacSurv q.1.2 * M.vacSurv q.2.2 *
        ((M.susc q.2.1 q.2.2 - M.susc q.1.1 q.1.2) *
          (exp (-(x * M.cumSusc q.1.1 q.1.2)) * exp (-(y * M.cumSusc q.2.1 q.2.2)) -
            exp (-(y * M.cumSusc q.1.1 q.1.2)) * exp (-(x * M.cumSusc q.2.1 q.2.2)))) := by
      simp only [hK, Prod.fst_swap, Prod.snd_swap]
      ring
    change K q + K q.swap ≤ 0
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hw h
  have hKi' : Integrable (fun q => K q.swap) (μw.prod μw) :=
    hKi.swap
  rw [integral_add hKi hKi', hswap, hKint] at hsum
  have hcross : A x * B y ≤ A y * B x := by linarith
  -- conclude
  have hBx := mul_integral_weighted_suscExp hσ hν hx.le
  have hBy := mul_integral_weighted_suscExp hσ hν hy.le
  change x * B x = _ at hBx
  change y * B y = _ at hBy
  rcases (le_or_gt M.stationarySusc 0) with hs | hs
  · have hCx : M.infectBeforeDose x = 0 := by
      have h := mt (stationarySusc_pos_iff hσ hν hx).2 (not_lt.2 hs)
      have h0 : 0 ≤ M.infectBeforeDose x := by
        rw [← hBx]
        exact mul_nonneg hx.le (integral_nonneg fun p => mul_nonneg (vacSurv_nonneg _)
          (mul_nonneg (hσ.susc_nonneg _ _) (exp_pos _).le))
      exact le_antisymm (not_lt.1 h) h0
    have hCy : M.infectBeforeDose y = 0 := by
      have h := mt (stationarySusc_pos_iff hσ hν hy).2 (not_lt.2 hs)
      have h0 : 0 ≤ M.infectBeforeDose y := by
        rw [← hBy]
        exact mul_nonneg hy.le (integral_nonneg fun p => mul_nonneg (vacSurv_nonneg _)
          (mul_nonneg (hσ.susc_nonneg _ _) (exp_pos _).le))
      exact le_antisymm (not_lt.1 h) h0
    have hB0x : B x = 0 := by
      rw [hCx] at hBx
      exact (mul_eq_zero.1 hBx).resolve_left hx.ne'
    have hB0y : B y = 0 := by
      rw [hCy] at hBy
      exact (mul_eq_zero.1 hBy).resolve_left hy.ne'
    rw [hB0x, hB0y, div_zero, div_zero, add_zero, add_zero]
    exact hlin
  · have hBxpos : 0 < B x := by
      have := (stationarySusc_pos_iff hσ hν hx).1 hs
      rw [← hBx] at this
      exact pos_of_mul_pos_right this hx.le
    have hBypos : 0 < B y := by
      have := (stationarySusc_pos_iff hσ hν hy).1 hs
      rw [← hBy] at this
      exact pos_of_mul_pos_right this hy.le
    have hdiv : A x / B x ≤ A y / B y := by
      rw [div_le_div_iff₀ hBxpos hBypos]
      exact hcross
    linarith

end Model

/-! ### Deterministic and SIRS-type susceptibility; uniqueness -/

namespace Model

variable {M : Model Θ Ω}

/-- **Deterministic susceptibility is comonotone.** If all curves agree on `[0, ∞)` and satisfy
`SuscAdmissible`, they are comonotone.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 4. -/
theorem comonotone_of_deterministic (hσ : M.SuscAdmissible)
    (hdet : ∀ ω ω' a, 0 ≤ a → M.susc ω a = M.susc ω' a) : M.Comonotone := by
  have hφ : ∀ ω ω' a, 0 ≤ a → M.cumSusc ω a = M.cumSusc ω' a := fun ω ω' a ha =>
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le ha] at hu
      exact hdet ω ω' u hu.1
  intro ω ω' a b ha hb h
  rw [hφ ω' ω b hb] at h
  have hba : b < a := by
    by_contra hab
    push Not at hab
    have := intervalIntegral.integral_interval_sub_left (hσ.intervalIntegrable_susc ω 0 b)
      (hσ.intervalIntegrable_susc ω 0 a)
    have hnn : 0 ≤ ∫ u in a..b, M.susc ω u :=
      intervalIntegral.integral_nonneg hab fun u _ => hσ.susc_nonneg ω u
    simp only [cumSusc] at h
    linarith
  rw [hdet ω' ω b hb]
  exact hσ.monotoneOn_susc ω hb ha hba.le

/-- **SIRS-type susceptibility is comonotone** (eq. (17) of the source). If every curve is
`σ_ω(a) = 1_{a ≥ T_R(ω)}` on `[0, ∞)` for some `T_R : Ω → ℝ`, the curves are comonotone.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 4 and eq. (17). -/
theorem comonotone_of_sirs {TR : Ω → ℝ}
    (hsirs : ∀ ω a, 0 ≤ a → M.susc ω a = if TR ω ≤ a then 1 else 0) : M.Comonotone := by
  intro ω ω' a b ha hb h
  have hφ0 : 0 ≤ M.cumSusc ω' b := intervalIntegral.integral_nonneg hb fun u hu => by
    rw [hsirs ω' u hu.1]
    split_ifs <;> norm_num
  have hpos : 0 < M.cumSusc ω a := lt_of_le_of_lt hφ0 h
  have hσa : M.susc ω a = 1 := by
    rw [hsirs ω a ha]
    split_ifs with hTa
    · rfl
    · exfalso
      have hzero : M.cumSusc ω a = 0 := by
        refine (intervalIntegral.integral_congr fun u hu => ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le ha] at hu
        push Not at hTa
        rw [hsirs ω u hu.1]
        simp [not_le.2 (lt_of_le_of_lt hu.2 hTa)]
      exact hpos.ne' hzero
  rw [hσa, hsirs ω' b hb]
  split_ifs <;> norm_num

/-- `F_e(x) > 1 / Σ` for `x > 0`, for comonotone curves with `Σ > 0`. -/
private theorem inv_stationarySusc_lt_endemicFunction (hM : M.Admissible) (hc : M.Comonotone)
    (hsusc : 0 < M.stationarySusc) {x : ℝ} (hx : 0 < x) :
    M.stationarySusc⁻¹ < M.endemicFunction x := by
  have hmono := strictMonoOn_endemicFunction hM hc
  have hlim := tendsto_endemicFunction hM hsusc
  have hle : M.stationarySusc⁻¹ ≤ M.endemicFunction (x / 2) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with y hy
    exact (hmono hy.1 (half_pos hx) hy.2).le
  exact hle.trans_lt (hmono (half_pos hx) hx (half_lt_self hx))

/-- **Threshold for comonotone curves** (Proposition 4 of the source). Under the standing
hypotheses `Admissible`, if the susceptibility curves are comonotone (in particular deterministic
or of SIRS type, see `comonotone_of_deterministic` and `comonotone_of_sirs`), an endemic
equilibrium exists if and only if `R₀ Σ > 1`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 4. -/
theorem exists_isEndemicEquilibrium_iff (hM : M.Admissible) (hc : M.Comonotone) :
    (∃ I S, M.IsEndemicEquilibrium I S) ↔ 1 < M.R0 * M.stationarySusc := by
  refine ⟨fun ⟨I, S, h⟩ => ?_, exists_isEndemicEquilibrium hM⟩
  have hσ := hM.suscAdmissible
  have hν := hM.vacAdmissible
  obtain ⟨hΛ, hF, -⟩ := h.endemicFunction_eq hM
  have hC : 0 < M.infectBeforeDose (M.forceOfInfection I) := by
    obtain ⟨h, hI0⟩ := h
    have hS : ∀ a, 0 ≤ a → S a = S 0 * M.vacSurv a *
        ∫ ω, exp (-(M.forceOfInfection I * M.cumSusc ω a)) ∂M.suscLaw := fun a ha => by
      rw [h.susceptible_eq a ha, hσ.exp_neg_integral_biasedSusc _ ha]
    have hbd := (integral_susceptible hσ hν hΛ.le (S 0) hS).2.2.1
    have h1 : 0 < S 0 * M.infectBeforeDose (M.forceOfInfection I) := by
      rw [← hbd, ← h.infected_boundary]
      exact hI0
    exact pos_of_mul_pos_right h1 h.susceptible_zero_nonneg
  have hsusc := (stationarySusc_pos_iff hσ hν hΛ).2 hC
  have hlt := inv_stationarySusc_lt_endemicFunction hM hc hsusc hΛ
  rw [hF, inv_lt_iff_one_lt_mul₀ hsusc] at hlt
  linarith [mul_comm M.R0 M.stationarySusc]

/-- **Uniqueness for comonotone curves** (Proposition 4 of the source). Under the standing
hypotheses `Admissible`, if the susceptibility curves are comonotone, any two endemic equilibria
`(I, S)` and `(I', S')` satisfy `I(a) = I'(a)` and `S(a) = S'(a)` for every `a ≥ 0`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Proposition 4. -/
theorem IsEndemicEquilibrium.eqOn_of_comonotone (hM : M.Admissible) (hc : M.Comonotone)
    {I S I' S' : ℝ → ℝ} (h : M.IsEndemicEquilibrium I S) (h' : M.IsEndemicEquilibrium I' S') :
    ∀ a, 0 ≤ a → I a = I' a ∧ S a = S' a := by
  obtain ⟨hΛ, hF, hprof⟩ := h.endemicFunction_eq hM
  obtain ⟨hΛ', hF', hprof'⟩ := h'.endemicFunction_eq hM
  have heq : M.forceOfInfection I = M.forceOfInfection I' :=
    (strictMonoOn_endemicFunction hM hc).injOn hΛ hΛ' (hF.trans hF'.symm)
  intro a ha
  rw [(hprof a ha).1, (hprof a ha).2, (hprof' a ha).1, (hprof' a ha).2, heq]
  exact ⟨rfl, rfl⟩

/-! ### The stationary mean susceptibility and the vaccination schedule -/

/-- `Σ` is the mean susceptibility at the disease-free equilibrium: for a susceptibility law
satisfying `SuscAdmissible` and a law of `T_V` satisfying `VacAdmissible`,
`Σ = ∫₀^∞ E[σ(a)] P(T_V > a) / E[T_V] da`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 3.2. -/
theorem stationarySusc_eq_integral_dfe (hσ : M.SuscAdmissible) (hν : VacAdmissible M.vacLaw) :
    M.stationarySusc = ∫ a in Ioi 0, (∫ ω, M.susc ω a ∂M.suscLaw) * M.dfeSusceptible a := by
  have h := integral_vacSurv_mul hσ hν (G := M.susc) hσ.measurable_susc (C := 1)
    fun ω a _ => hσ.abs_susc_le ω a
  have h' : ∫ p, M.cumSusc p.1 p.2 ∂(M.suscLaw.prod M.vacLaw) =
      ∫ a in Ioi 0, M.vacSurv a * ∫ ω, M.susc ω a ∂M.suscLaw := h.symm
  rw [stationarySusc, h', div_eq_mul_inv, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [dfeSusceptible]
  ring

/-- `Φ(t) = E[φ(t)]`: the mean cumulative susceptibility is the cumulative mean
susceptibility. -/
private theorem SuscAdmissible.meanCumSusc_eq (hσ : M.SuscAdmissible) (t : ℝ) :
    M.meanCumSusc t = ∫ ω, M.cumSusc ω t ∂M.suscLaw := by
  have := hσ.isProbabilityMeasure_suscLaw
  have hfin : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) t)) :=
    isFiniteMeasure_restrict.2 ((measure_mono uIoc_subset_uIcc).trans_lt
      isCompact_uIcc.measure_lt_top).ne
  refine intervalIntegral_integral_swap ?_
  exact Integrable.of_bound (hσ.measurable_susc.comp measurable_swap).aestronglyMeasurable 1
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hσ.abs_susc_le _ _)

private theorem SuscAdmissible.continuous_meanCumSusc (hσ : M.SuscAdmissible) :
    Continuous M.meanCumSusc := by
  have := hσ.isProbabilityMeasure_suscLaw
  refine intervalIntegral.continuous_primitive (fun a b => ?_) 0
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ (ae_of_all _ fun u => ?_)
  · exact ((hσ.measurable_susc.comp measurable_swap).stronglyMeasurable.integral_prod_right
      (f := fun (a : ℝ) (ω : Ω) => M.susc ω a) (ν := M.suscLaw)).aestronglyMeasurable
  · change ‖∫ ω, M.susc ω u ∂M.suscLaw‖ ≤ 1
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ω => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs]
    exact hσ.abs_susc_le ω u

private theorem SuscAdmissible.abs_meanCumSusc_le (hσ : M.SuscAdmissible) (t : ℝ) :
    |M.meanCumSusc t| ≤ |t| := by
  have := hσ.isProbabilityMeasure_suscLaw
  rw [hσ.meanCumSusc_eq]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |M.cumSusc ω t| ∂M.suscLaw ≤ ∫ _ : Ω, |t| ∂M.suscLaw :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun ω => hσ.abs_cumSusc_le ω t)
    _ = |t| := by simp

/-- **`Φ` is convex** (Section 4.2 of the source). For a susceptibility law satisfying
`SuscAdmissible`, `Φ(t) = ∫₀^t E[σ(a)] da` is convex on `[0, ∞)`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4.2. -/
theorem SuscAdmissible.convexOn_meanCumSusc (hσ : M.SuscAdmissible) :
    ConvexOn ℝ (Ici 0) M.meanCumSusc := by
  have := hσ.isProbabilityMeasure_suscLaw
  set m : ℝ → ℝ := fun a => ∫ ω, M.susc ω a ∂M.suscLaw with hm
  have hmono : MonotoneOn m (Ici 0) := fun a ha b hb hab =>
    integral_mono (Integrable.of_bound ((hσ.measurable_susc.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hσ.abs_susc_le ω a))
      (Integrable.of_bound ((hσ.measurable_susc.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hσ.abs_susc_le ω b))
      fun ω => hσ.monotoneOn_susc ω ha hb hab
  have hmi : ∀ a b, IntervalIntegrable m volume a b := fun a b => by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ (ae_of_all _ fun u => ?_)
    · exact ((hσ.measurable_susc.comp measurable_swap).stronglyMeasurable.integral_prod_right
        (f := fun (a : ℝ) (ω : Ω) => M.susc ω a) (ν := M.suscLaw)).aestronglyMeasurable
    · change ‖∫ ω, M.susc ω u ∂M.suscLaw‖ ≤ 1
      refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ω => ?_)).trans
        (by simp)
      rw [Real.norm_eq_abs]
      exact hσ.abs_susc_le ω u
  have hsub : ∀ a b, M.meanCumSusc b - M.meanCumSusc a = ∫ u in a..b, m u := fun a b =>
    intervalIntegral.integral_interval_sub_left (hmi 0 b) (hmi 0 a)
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} hx hz hxy hyz => ?_
  have hy : y ∈ Ici (0 : ℝ) := le_trans hx hxy.le
  rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz), hsub, hsub]
  have h1 : ∫ u in x..y, m u ≤ (y - x) * m y := by
    have := intervalIntegral.integral_mono_on hxy.le (hmi x y) intervalIntegrable_const
      fun u hu => hmono (le_trans hx hu.1) hy hu.2
    simpa [mul_comm] using this
  have h2 : (z - y) * m y ≤ ∫ u in y..z, m u := by
    have := intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const (hmi y z)
      fun u hu => hmono hy (le_trans hy hu.1) hu.1
    simpa [mul_comm] using this
  have hzy : 0 < z - y := sub_pos.2 hyz
  have hyx : 0 < y - x := sub_pos.2 hxy
  nlinarith

/-- `Σ = E[Φ(T_V)] / E[T_V]` (Section 4.2 of the source), for a susceptibility law satisfying
`SuscAdmissible` and a law of `T_V` that is a probability measure with a finite mean.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4.2. -/
theorem stationarySusc_eq_integral_meanCumSusc (hσ : M.SuscAdmissible)
    (hν : IsProbabilityMeasure M.vacLaw) (hint : Integrable id M.vacLaw) :
    M.stationarySusc = (∫ t, M.meanCumSusc t ∂M.vacLaw) / M.meanVacPeriod := by
  have := hσ.isProbabilityMeasure_suscLaw
  have hi : Integrable (fun p : Ω × ℝ => M.cumSusc p.1 p.2) (M.suscLaw.prod M.vacLaw) :=
    Integrable.mono' (hint.abs.comp_snd M.suscLaw) hσ.measurable_cumSusc.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hσ.abs_cumSusc_le p.1 p.2)
  rw [stationarySusc, integral_prod_symm _ hi]
  simp_rw [hσ.meanCumSusc_eq]

end Model

namespace Model

variable {M : Model Θ Ω}

private theorem SuscAdmissible.withVacLaw (hσ : M.SuscAdmissible) (ν : Measure ℝ) :
    (M.withVacLaw ν).SuscAdmissible :=
  ⟨hσ.1, hσ.2, hσ.3, hσ.4, hσ.5⟩

private theorem SuscAdmissible.integrable_meanCumSusc (hσ : M.SuscAdmissible) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hint : Integrable id ν) : Integrable M.meanCumSusc ν :=
  Integrable.mono' hint.abs hσ.continuous_meanCumSusc.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hσ.abs_meanCumSusc_le t)

/-- **Evenly spaced doses are optimal for a fixed cost** (Section 4.2 of the source). For a
susceptibility law satisfying `SuscAdmissible` and a law `ν` of the time between two doses that
is a probability measure on `[0, ∞)` with finite mean `m > 0`, the stationary mean
susceptibility of `M.withVacLaw ν` is at least `Φ(m) / m` (Jensen's inequality, since `Φ` is
convex). Equality holds for doses exactly `m` apart (`stationarySusc_dirac`).

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4.2. -/
theorem meanCumSusc_div_le_stationarySusc (hσ : M.SuscAdmissible) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h0 : ν (Iio 0) = 0) (hint : Integrable id ν) {m : ℝ}
    (hm : ∫ t, t ∂ν = m) (hmpos : 0 < m) :
    M.meanCumSusc m / m ≤ (M.withVacLaw ν).stationarySusc := by
  have hσ' := hσ.withVacLaw ν
  rw [stationarySusc_eq_integral_meanCumSusc hσ' (inferInstanceAs (IsProbabilityMeasure ν))
    hint]
  change M.meanCumSusc m / m ≤ (∫ t, M.meanCumSusc t ∂ν) / ∫ t, t ∂ν
  rw [hm]
  refine div_le_div_of_nonneg_right ?_ hmpos.le
  have hnn : ∀ᵐ t ∂ν, t ∈ Ici (0 : ℝ) := by
    rw [ae_iff]
    simpa [not_le] using (show ν {a : ℝ | a < 0} = 0 from h0)
  have h := hσ.convexOn_meanCumSusc.map_integral_le hσ.continuous_meanCumSusc.continuousOn
    isClosed_Ici hnn hint (hσ.integrable_meanCumSusc hint)
  simpa [hm] using h

/-- For a susceptibility law satisfying `SuscAdmissible` and doses exactly `m` apart (the Dirac
law at a real `m`), `Σ = Φ(m) / m`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4.2. -/
theorem stationarySusc_dirac (hσ : M.SuscAdmissible) (m : ℝ) :
    (M.withVacLaw (Measure.dirac m)).stationarySusc = M.meanCumSusc m / m := by
  have hσ' := hσ.withVacLaw (Measure.dirac m)
  rw [stationarySusc_eq_integral_meanCumSusc hσ'
    (inferInstanceAs (IsProbabilityMeasure (Measure.dirac m)))
    (integrable_dirac (by simp))]
  change (∫ t, M.meanCumSusc t ∂(Measure.dirac m)) / ∫ t, t ∂(Measure.dirac m) = _
  rw [integral_dirac, integral_dirac]

/-- The convex order on laws of nonnegative times: `ν₁` is smaller than `ν₂` when
`∫ g dν₁ ≤ ∫ g dν₂` for every function `g` that is convex on `[0, ∞)` and integrable for both
laws.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4.2. -/
def ConvexOrderLE (ν₁ ν₂ : Measure ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ConvexOn ℝ (Ici 0) g → Integrable g ν₁ → Integrable g ν₂ →
    ∫ t, g t ∂ν₁ ≤ ∫ t, g t ∂ν₂

/-- **Less dispersed schedules are better** (Section 4.2 of the source). For a susceptibility law
satisfying `SuscAdmissible` and two laws `ν₁`, `ν₂` of the time between two doses that are
probability measures with finite means, with `ν₁((-∞, 0)) = 0` and `ν₁` smaller than `ν₂` in the
convex order, the stationary mean susceptibility of `M.withVacLaw ν₁` is at most that of
`M.withVacLaw ν₂`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4.2. -/
theorem stationarySusc_le_of_convexOrderLE (hσ : M.SuscAdmissible) {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (h₁ : ν₁ (Iio 0) = 0)
    (hi₁ : Integrable id ν₁) (hi₂ : Integrable id ν₂) (hcx : ConvexOrderLE ν₁ ν₂) :
    (M.withVacLaw ν₁).stationarySusc ≤ (M.withVacLaw ν₂).stationarySusc := by
  rw [stationarySusc_eq_integral_meanCumSusc (hσ.withVacLaw ν₁)
      (inferInstanceAs (IsProbabilityMeasure ν₁)) hi₁,
    stationarySusc_eq_integral_meanCumSusc (hσ.withVacLaw ν₂)
      (inferInstanceAs (IsProbabilityMeasure ν₂)) hi₂]
  change (∫ t, M.meanCumSusc t ∂ν₁) / ∫ t, t ∂ν₁ ≤ (∫ t, M.meanCumSusc t ∂ν₂) / ∫ t, t ∂ν₂
  have hmean : ∫ t, t ∂ν₁ = ∫ t, t ∂ν₂ := by
    refine le_antisymm (hcx id (convexOn_id (convex_Ici 0)) hi₁ hi₂) ?_
    have h := hcx (fun t => -t) (concaveOn_id (convex_Ici 0)).neg hi₁.neg hi₂.neg
    have h' : -(∫ t, t ∂ν₁) ≤ -(∫ t, t ∂ν₂) := by
      rw [← integral_neg, ← integral_neg]
      exact h
    linarith
  have hnn : 0 ≤ ∫ t, t ∂ν₁ := by
    refine integral_nonneg_of_ae ?_
    rw [EventuallyLE, ae_iff]
    simpa [not_le] using (show ν₁ {a : ℝ | a < 0} = 0 from h₁)
  rw [← hmean]
  exact div_le_div_of_nonneg_right (hcx _ hσ.convexOn_meanCumSusc
    (hσ.integrable_meanCumSusc hi₁) (hσ.integrable_meanCumSusc hi₂)) hnn

/-- **More doses lower `Σ`** (Section 4.2 of the source). For a susceptibility law satisfying
`SuscAdmissible` and a law `ν` of the time `T_V` between two doses that is a probability measure
on `[0, ∞)` with finite mean, the stationary mean susceptibility of the law of `m T_V` is
non-decreasing in `m > 0`.

Source: F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent
endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z;
preprint arXiv:2306.13633v3, Section 4.2. -/
theorem monotoneOn_stationarySusc_scale (hσ : M.SuscAdmissible) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h0 : ν (Iio 0) = 0) (hint : Integrable id ν) :
    MonotoneOn (fun m => (M.withVacLaw (ν.map fun t => m * t)).stationarySusc) (Ioi 0) := by
  have hnn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]
    simpa [not_le] using (show ν {a : ℝ | a < 0} = 0 from h0)
  have hE : 0 ≤ ∫ t, t ∂ν := integral_nonneg_of_ae hnn
  have key : ∀ m, 0 < m → (M.withVacLaw (ν.map fun t => m * t)).stationarySusc =
      (∫ t, M.meanCumSusc (m * t) / m ∂ν) / ∫ t, t ∂ν := by
    intro m hm
    have hmeas : Measurable fun t : ℝ => m * t := measurable_const.mul measurable_id
    have hint' : Integrable id (ν.map fun t => m * t) :=
      (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).2 (hint.const_mul m)
    rw [stationarySusc_eq_integral_meanCumSusc (hσ.withVacLaw _)
      (inferInstanceAs (IsProbabilityMeasure (ν.map fun t => m * t))) hint']
    change (∫ t, M.meanCumSusc t ∂(ν.map fun t => m * t)) /
      ∫ t, t ∂(ν.map fun t => m * t) = _
    rw [integral_map hmeas.aemeasurable hσ.continuous_meanCumSusc.aestronglyMeasurable,
      integral_map (f := fun t => t) hmeas.aemeasurable measurable_id.aestronglyMeasurable,
      integral_const_mul, integral_div]
    field_simp
  intro m (hm : 0 < m) m' (hm' : 0 < m') hmm
  simp only
  rw [key m hm, key m' hm']
  refine div_le_div_of_nonneg_right ?_ hE
  have hint1 : ∀ c, 0 < c → Integrable (fun t => M.meanCumSusc (c * t) / c) ν := fun c hc =>
    Integrable.mono' (hint.abs) ((hσ.continuous_meanCumSusc.comp
      (continuous_const.mul continuous_id)).div_const c).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hc, div_le_iff₀ hc]
        calc |M.meanCumSusc (c * t)| ≤ |c * t| := hσ.abs_meanCumSusc_le _
          _ = |t| * c := by rw [abs_mul, abs_of_pos hc, mul_comm]
        )
  refine integral_mono_ae (hint1 m hm) (hint1 m' hm') (hnn.mono fun t ht => ?_)
  change M.meanCumSusc (m * t) / m ≤ M.meanCumSusc (m' * t) / m'
  rcases ht.lt_or_eq with htpos | htz
  · have hΦ0 : M.meanCumSusc 0 = 0 := intervalIntegral.integral_same
    have hsec := hσ.convexOn_meanCumSusc.secant_mono (a := 0) (x := m * t) (y := m' * t)
      (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (mul_pos hm htpos).le)
      (Set.mem_Ici.2 (mul_pos hm' htpos).le) (mul_pos hm htpos).ne' (mul_pos hm' htpos).ne'
      (mul_le_mul_of_nonneg_right hmm htpos.le)
    simp only [hΦ0, sub_zero] at hsec
    have e1 : M.meanCumSusc (m * t) / m = t * (M.meanCumSusc (m * t) / (m * t)) := by
      field_simp
    have e2 : M.meanCumSusc (m' * t) / m' = t * (M.meanCumSusc (m' * t) / (m' * t)) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hsec htpos.le
  · rw [← htz]
    simp [intervalIntegral.integral_same, meanCumSusc]

end Model

end Domains.Biology.Epidemiology.WaningImmunityRecurrentVaccination
