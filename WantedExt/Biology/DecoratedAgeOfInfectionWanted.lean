/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DecoratedAgeOfInfection

/-!
# Decorated age-of-infection model and compartment counts

In the Kermack–McKendrick age-of-infection model, `n(t, a)` is the density at time `t` of the
individuals infected at time `t - a`, so that `a ≥ 0` is the age of infection, and `τ(a)` is the
mean rate at which an individual of age `a` causes new infections. The model is
`∂ₜn + ∂ₐn = 0` with `n(t, 0) = S(t) ∫₀^∞ n(t, a) τ(a) da`, `n(0, a) = x₀ g(a)` and
`S(t) = 1 - ∫₀^∞ n(t, a) da`, where `0 ≤ x₀ ≤ 1` and `g` is a probability density. The density
counts every individual ever infected, not only infectious ones, so the equation has no recovery
term.

Compartments are recovered by decorating the age profile with a life-cycle process: if `X(a)` is
the compartment of a typical individual at age of infection `a` and `p(a, i) = ℙ(X(a) = i)`, the
size of compartment `i` at time `t` is `nᵢ(t) = ∫₀^∞ n(t, a) p(a, i) da`.

If the life cycle starts in `I` and jumps to `R` at rate `γ > 0`, and an individual infects at
constant rate `β` while in `I`, then `τ(a) = βe^{-γa}`, and `S` together with
`I(t) = ∫₀^∞ n(t, a) e^{-γa} da` and `R(t) = ∫₀^∞ n(t, a) (1 - e^{-γa}) da` solve the
Kermack–McKendrick SIR system `Ṡ = -βIS`, `İ = βIS - γI`, `Ṙ = γI`.

The source prints the last equation as `Ṙ = -γI`; that sign is a misprint (recovered individuals
accumulate at rate `γI`), and the statement below uses the corrected `+γI`.

## Main statements

* `decorated_age_of_infection_sir`: the SIR life cycle gives the occupation probabilities
  `e^{-γa}` and `1 - e^{-γa}`, and the decorated compartment sizes solve the SIR system.

## References

* F. Foutel-Rodier, F. Blanquart, P. Courau, P. Czuppon, J.-J. Duchamps, J. Gamblin,
  É. Kerdoncuff, R. Kulathinal, L. Régnier, L. Vuduc, A. Lambert and E. Schertzer, *From
  individual-based epidemic models to McKendrick–von Foerster PDEs: a guide to modeling and
  inferring COVID-19 dynamics*, J. Math. Biol. 85 (2022), article 43,
  doi:10.1007/s00285-022-01794-4, Section 1.2, Eqs. (1)–(3).
* W. O. Kermack and A. G. McKendrick, *A contribution to the mathematical theory of epidemics*,
  Proc. R. Soc. Lond. A 115 (1927), 700–721, doi:10.1098/rspa.1927.0118.
-/

@[expose] public section

open MeasureTheory Set Real ProbabilityTheory
open Domains.Biology.Epidemiology.DecoratedAgeOfInfection

namespace WantedExt.Biology.DecoratedAgeOfInfectionWanted

/-- **SIR as a special case of the decorated age-of-infection model.** Let `n(t, a)` solve the
Kermack–McKendrick age-of-infection model on every horizon `[0, T]` (`IsSolution T x₀ g τ n`,
which reads the transport equation along characteristics, with the boundary inflow at times
`t > 0` only, so no compatibility condition is imposed at `(0, 0)`), with admissible parameters
(`IsAdmissible x₀ g τ`: `0 ≤ x₀ ≤ 1`, `g` a probability density on `[0, ∞)`, `τ` nonnegative on
`[0, ∞)` and integrable on `(0, ∞)`). If `γ > 0`, `β ≥ 0` and `τ(a) = β e^{-γa}` for `a ≥ 0`
(the rate of an individual that infects at constant rate `β` while in `I`), and the life-cycle
process `X = sirLifeCycle E` (which starts in `I` and jumps to `R` at time `E`) has a measurable
jump time with law `expMeasure γ`, then the occupation probabilities are `ℙ(X(a) = I) = e^{-γa}`
and `ℙ(X(a) = R) = 1 - e^{-γa}` for `a ≥ 0`, and `S = susceptible n` with the decorated
compartment sizes `I(t) = compartmentSize n (sirOccupancy γ) t infective` and
`R(t) = compartmentSize n (sirOccupancy γ) t removed` satisfy `Ṡ = -βIS`, `İ = βIS - γI` and
`Ṙ = γI` at every time `t ≥ 0`, with derivatives within `Ici 0` (one-sided at `t = 0`). The
equation `Ṙ = γI` is the corrected form: the source prints `Ṙ = -γI`, a misprint.
Foutel-Rodier et al. take `β, γ > 0`; the statement also allows `β = 0`.

Source: F. Foutel-Rodier et al., *From individual-based epidemic models to
McKendrick–von Foerster PDEs: a guide to modeling and inferring COVID-19 dynamics*,
J. Math. Biol. 85 (2022), article 43, doi:10.1007/s00285-022-01794-4, Section 1.2,
Eqs. (1)–(3); W. O. Kermack and A. G. McKendrick, *A contribution to the mathematical theory
of epidemics*, Proc. R. Soc. Lond. A 115 (1927), 700–721, doi:10.1098/rspa.1927.0118. -/
theorem_wanted decorated_age_of_infection_sir
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Ω → ℝ)
    (β γ x₀ : ℝ) (g τ : ℝ → ℝ) (n : ℝ → ℝ → ℝ)
    (hA : IsAdmissible x₀ g τ)
    (h : ∀ T, IsSolution T x₀ g τ n)
    (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hτ : ∀ a, 0 ≤ a → τ a = β * exp (-(γ * a)))
    (hE : Measurable E) (hlaw : P.map E = expMeasure γ) :
    (∀ a, 0 ≤ a → occupancy P (sirLifeCycle E) a .infective = exp (-(γ * a)) ∧
      occupancy P (sirLifeCycle E) a .removed = 1 - exp (-(γ * a))) ∧
    ∀ t, 0 ≤ t →
      HasDerivWithinAt (susceptible n)
        (-(β * susceptible n t * compartmentSize n (sirOccupancy γ) t .infective))
        (Ici 0) t ∧
      HasDerivWithinAt (fun s => compartmentSize n (sirOccupancy γ) s .infective)
        (β * susceptible n t * compartmentSize n (sirOccupancy γ) t .infective -
          γ * compartmentSize n (sirOccupancy γ) t .infective) (Ici 0) t ∧
      HasDerivWithinAt (fun s => compartmentSize n (sirOccupancy γ) s .removed)
        (γ * compartmentSize n (sirOccupancy γ) t .infective) (Ici 0) t

end WantedExt.Biology.DecoratedAgeOfInfectionWanted
