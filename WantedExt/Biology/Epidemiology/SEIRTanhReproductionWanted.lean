/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SEIRTanhReproduction

/-!
# Interventions are never made up for in the SEIR final size

In the SEIR model driven by an effective reproduction number `R(t)`
(`Domains.Biology.Epidemiology.SEIRTanhReproduction.IsSolution`, the model of the
hyperbolic-tangent intervention ansatz), an intervention that never raises the reproduction
number above its pre-intervention value `R₀` leaves at least as many susceptibles at the end of
the epidemic as the constant-`R₀` epidemic with the same initial data: the infections an
intervention prevents are never made up for in the final-size relation.

Integrating `S' / S = -R 𝓡'` over `[0, t]` and using `R ≤ R₀` with `𝓡' = γ I ≥ 0` gives
`S(t) ≥ S(0) exp(-R₀ (𝓡(t) - 𝓡(0)))`, so the limit `s̃` satisfies `φ(s̃) ≥ 0` for
`φ(s) = s - s₀ exp(-R₀ (1 - s - r₀))`. The function `φ` is strictly concave, vanishes at the
constant-`R₀` final size `s∞ ≤ s₀`, and `φ(s₀) = s₀ (1 - exp(-R₀ (e₀ + i₀))) ≥ 0`, so
`{φ ≥ 0}` is an interval with left endpoint `s∞`, whence `s̃ ≥ s∞`.

The SIR analogue over a finite control window, for the first integral of the uncontrolled flow,
is `IsControlledSolution.finalSusceptible_le` of
`Domains.Biology.Epidemiology.SIRSingleSwitchIntervention`.

## References

* K. Linka, M. Peirlinck and E. Kuhl, "The reproduction number of COVID-19 and its correlation
  with public health interventions", Computational Mechanics (2020), Methods ("Epidemiology
  modeling") and Appendix, Eqs. (18)–(22), https://doi.org/10.1007/s00466-020-01880-8.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SEIRTanhReproductionWanted

open Filter Domains.Biology.Epidemiology.SEIRTanhReproduction
open scoped Topology

/-- **An intervention never costs susceptibles in the final size.** Let `(S, E, I, 𝓡)` solve
the SEIR system of a normalized closed population (`N = 1`) with latency rate `σ > 0`, removal
rate `γ > 0` and a continuous effective reproduction number `R` with `0 ≤ R(t) ≤ R₀` for every
`t ≥ 0`, from nonnegative initial compartments summing to one with `S(0) > 0` and a positive
exposed-plus-infectious seed. Let `(S', E', I', 𝓡')` solve the same system with the constant
reproduction number `R₀` and the same initial compartments. If both susceptible compartments
converge, the limit under `R` is at least the limit under the constant `R₀`.

Source: K. Linka, M. Peirlinck and E. Kuhl, "The reproduction number of COVID-19 and its
correlation with public health interventions", Computational Mechanics (2020), Methods
("Epidemiology modeling") and Appendix, Eqs. (18)–(22),
https://doi.org/10.1007/s00466-020-01880-8. -/
public theorem_wanted final_susceptible_ge_of_reproductionNumber_le
    (R : ℝ → ℝ) (R₀ σ γ : ℝ) (S E I Rec S' E' I' Rec' : ℝ → ℝ)
    (hR : Continuous R) (hσ : 0 < σ) (hγ : 0 < γ)
    (hsol : IsSolution R σ γ 1 S E I Rec)
    (hsol' : IsSolution (fun _ => R₀) σ γ 1 S' E' I' Rec')
    (hRnonneg : ∀ t, 0 ≤ t → 0 ≤ R t) (hRle : ∀ t, 0 ≤ t → R t ≤ R₀)
    (hS₀ : 0 < S 0) (hE₀ : 0 ≤ E 0) (hI₀ : 0 ≤ I 0) (hRec₀ : 0 ≤ Rec 0)
    (htotal : S 0 + E 0 + I 0 + Rec 0 = 1) (hseed : 0 < E 0 + I 0)
    (hS' : S' 0 = S 0) (hE' : E' 0 = E 0) (hI' : I' 0 = I 0) (hRec' : Rec' 0 = Rec 0)
    (Sinf Sinf' : ℝ) (hSinf : Tendsto S atTop (𝓝 Sinf))
    (hSinf' : Tendsto S' atTop (𝓝 Sinf')) :
    Sinf' ≤ Sinf

end WantedExt.Biology.Epidemiology.SEIRTanhReproductionWanted
