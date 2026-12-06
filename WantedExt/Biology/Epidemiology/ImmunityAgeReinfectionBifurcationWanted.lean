/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ImmunityAgeReinfection

/-!
# Backward bifurcation from waning immunity with immunity-age structure

In the SEAIR model of Jing, Xue and Yang (2024) with immune individuals structured by immunity
age (`Domains.Biology.Epidemiology.ImmunityAgeReinfection`), immune individuals of immunity age
`τ` are reinfected at rate `β̄ β_{r0}(τ) λ`, with `λ = (θ E + ε A + I) / N`. Under the source's
hypotheses, the basic reproduction number `R₀` is an increasing affine function of the
reinfection scale `β̄`, equal to `1` at the critical scale `β̄*` (`Params.criticalBeta`,
`Params.reproductionNumber_eq_one_add`). In the source's proof (§2), linearizing the stationary
problem at the disease-free equilibrium `P₀` gives a simple zero eigenvalue at `β̄ = β̄*`, a
Lyapunov–Schmidt reduction gives a scalar bifurcation equation whose quadratic coefficient is the
coefficient `a` of eq. (3), with its misprint corrected (`Params.bifurcationCoefficient`), and the
transversality coefficient is positive. Their Theorem 1.1: at `R₀ = 1` the disease-free
equilibrium undergoes a transcritical bifurcation, backward if `a > 0` and forward if `a < 0`.

The theorem below states the bifurcation as `Params.HasTranscriticalBifurcation`: near
`(β̄*, P₀)`, the equilibria with `E ≠ 0` form one branch, parametrized by `E`, through `P₀`, whose
reinfection scale has a nonzero slope against `E` at `E = 0`, with nonnegative equilibria for
`E > 0`; distances are those of the source's state space `ℝ⁴ × L¹(0, ∞)`. Backward means a
negative slope, so that the endemic equilibria near `P₀` have `R₀ < 1`, and forward a positive
one (`Params.HasTranscriticalBifurcation.backward`, `Params.HasTranscriticalBifurcation.forward`).
The source takes `β̄ ∈ (0, ∞)` and `β̄*` the value of `β̄` at which `R₀ = 1`; the hypothesis
`0 < β̄*` makes that explicit (`Params.criticalBeta_pos_iff`: `R₀ < 1` at `β̄ = 0`).

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241,
<https://doi.org/10.1016/j.aml.2024.109241>; preprint arXiv:2406.01957, eq. (1)–(3),
Theorem 1.1 and §2. Locators follow the preprint.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ImmunityAgeReinfectionBifurcationWanted

open Domains.Biology.Epidemiology.ImmunityAgeReinfection

-- Not stated: the case `a = 0`, which the source leaves aside, and its numerical observations
-- (§3), such as the saddle-node bifurcations on the bifurcating branches and the bistability they
-- produce, which the theorem does not imply.

/-- **Backward and forward bifurcation from waning immunity** (Jing, Xue and Yang 2024,
Theorem 1.1). Assume the source's standing hypotheses (`Params.Admissible`: positive rates,
`0 < ρ ≤ 1`, `θ, ε ∈ (0, 1]`, and a reinfection profile `β_{r0}` increasing on `[0, ∞)` with
values in `(0, 1]`) and a positive critical reinfection scale `β̄*` (`Params.criticalBeta`, at
which `R₀ = 1` by `Params.reproductionNumber_criticalBeta`). If the coefficient `a` of eq. (3),
with its misprint corrected (`Params.bifurcationCoefficient`), is positive, the disease-free
equilibrium undergoes at `β̄ = β̄*` a transcritical bifurcation
(`Params.HasTranscriticalBifurcation`) along a branch of negative slope: it is backward, so that
the endemic equilibria near the disease-free equilibrium have `R₀ < 1`
(`Params.HasTranscriticalBifurcation.backward`). If `a < 0`, it undergoes one along a branch of
positive slope: it is forward, so that those equilibria have `R₀ > 1`
(`Params.HasTranscriticalBifurcation.forward`).

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), Theorem 1.1, eq. (3) and §2. -/
theorem_wanted transcritical_bifurcation_criticalBeta (p : Params) (hp : p.Admissible)
    (hβ : 0 < p.criticalBeta) :
    (0 < p.bifurcationCoefficient → ∃ slope < 0, p.HasTranscriticalBifurcation slope) ∧
      (p.bifurcationCoefficient < 0 → ∃ slope > 0, p.HasTranscriticalBifurcation slope)

end WantedExt.Biology.Epidemiology.ImmunityAgeReinfectionBifurcationWanted
