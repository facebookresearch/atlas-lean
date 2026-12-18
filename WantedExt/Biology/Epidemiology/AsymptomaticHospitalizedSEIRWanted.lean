/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reproduction number and final size with asymptomatic and hospitalized classes

Gumel, Iboi, Ngonghala and Elbasha split a closed population, with no births and no background
deaths, into susceptible `S`, exposed `E`, asymptomatic infectious `Iₐ`, symptomatic infectious
`I_s`, hospitalized or isolated `I_h` and recovered `R`, with standard incidence
`(βₐIₐ + β_sI_s + β_hI_h) S / N` on the living population `N = S + E + Iₐ + I_s + I_h + R`, an
asymptomatic fraction `r` of the exposed, hospitalization rate `φ_s` and disease-induced death
rates `δ_s` and `δ_h`. Every state `(S*, 0, 0, 0, 0, R*)` with `S* > 0` is a disease-free
equilibrium, so the disease-free states form a continuum.

The state is a vector in `Fin 6 → ℝ` ordered `(S, E, Iₐ, I_s, I_h, R)` and the infected classes
are ordered `(E, Iₐ, I_s, I_h)`, as the source orders them. `field` is the right-hand side,
`newInfectionMatrix` and `transferMatrix` are the matrices `F` and `V` of the next-generation
construction at a disease-free equilibrium with susceptible fraction `s = S*/N*`, and `R0` is
their `R₀ = ρ(F V⁻¹)`, the `R0` of `Domains.Biology.Epidemiology.NextGenerationMatrix`.

## Main statements

* `r0Formula_stability_and_finalSize`: the three parts of the page's theorem, for admissible
  parameters — the closed form `R₀ = Rₐ + R_s + R_h`; convergence of every solution to a
  disease-free equilibrium of the continuum when `R₀ ≤ 1` at `s = 1`; and the final-size
  relation, an inequality that becomes an equality without disease-induced mortality.

Sources: A. B. Gumel, E. A. Iboi, C. N. Ngonghala and E. H. Elbasha, "A primer on using
mathematics to understand COVID-19 dynamics: Modeling, analysis and simulations", Infectious
Disease Modelling 6 (2021), 148-168, Section 2, model (1), Eqs. (2)-(4) and Theorems 2.2 and
2.3, https://doi.org/10.1016/j.idm.2020.11.005, for the model, the reproduction number and the
convergence; J. Arino, F. Brauer, P. van den Driessche, J. Watmough and J. Wu, "A final size
relation for epidemic models", Mathematical Biosciences and Engineering 4 (2007), 159-175,
Theorem 5.1 and the inequality for a non-increasing contact rate that follows it in Section 5,
https://doi.org/10.3934/mbe.2007.4.159, for the final-size relation as stated here. Gumel,
Iboi, Ngonghala and Elbasha's Theorem 2.3 prints that relation with `1/S(0)` in place of
`1/N(0)` and with `βs` in place of `βh`; the form stated here is Arino, Brauer, van den
Driessche, Watmough and Wu's inequality for this model, whose `βh` is also the one the
Lyapunov coefficient `g₂` of the source's own Theorem 2.2 uses.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AsymptomaticHospitalizedSEIRWanted

open Filter Topology

/-- **Parameters of the model**, with no sign assumptions: the transmission rates `βa`, `βs`
and `βh` of the asymptomatic, symptomatic and hospitalized classes, the progression rate `σ`
out of the exposed class, the asymptomatic fraction `r` of the exposed, the recovery rates
`γa`, `γs` and `γh`, the hospitalization (isolation) rate `φs` of symptomatic individuals, and
the disease-induced death rates `δs` and `δh` of the symptomatic and the hospitalized. -/
structure Params where
  /-- Transmission rate `βa` of asymptomatic infectious individuals. -/
  βa : ℝ
  /-- Transmission rate `βs` of symptomatic infectious individuals. -/
  βs : ℝ
  /-- Transmission rate `βh` of hospitalized or isolated individuals. -/
  βh : ℝ
  /-- Progression rate `σ` out of the exposed class. -/
  σ : ℝ
  /-- Fraction `r` of the exposed who become asymptomatic. -/
  r : ℝ
  /-- Recovery rate `γa` of asymptomatic infectious individuals. -/
  γa : ℝ
  /-- Recovery rate `γs` of symptomatic infectious individuals. -/
  γs : ℝ
  /-- Recovery rate `γh` of hospitalized or isolated individuals. -/
  γh : ℝ
  /-- Hospitalization (isolation) rate `φs` of symptomatic infectious individuals. -/
  φs : ℝ
  /-- Disease-induced death rate `δs` of symptomatic infectious individuals. -/
  δs : ℝ
  /-- Disease-induced death rate `δh` of hospitalized or isolated individuals. -/
  δh : ℝ

namespace Params

/-- **The source's parameter conditions**: the asymptomatic fraction satisfies `0 < r ≤ 1`, the
hospitalization rate and the disease-induced death rates are nonnegative, and every other
parameter is positive. -/
structure Admissible (P : Params) : Prop where
  /-- The asymptomatic transmission rate is positive. -/
  βa_pos : 0 < P.βa
  /-- The symptomatic transmission rate is positive. -/
  βs_pos : 0 < P.βs
  /-- The hospitalized transmission rate is positive. -/
  βh_pos : 0 < P.βh
  /-- The progression rate out of the exposed class is positive. -/
  σ_pos : 0 < P.σ
  /-- The asymptomatic fraction is positive. -/
  r_pos : 0 < P.r
  /-- The asymptomatic fraction is at most one. -/
  r_le_one : P.r ≤ 1
  /-- The asymptomatic recovery rate is positive. -/
  γa_pos : 0 < P.γa
  /-- The symptomatic recovery rate is positive. -/
  γs_pos : 0 < P.γs
  /-- The hospitalized recovery rate is positive. -/
  γh_pos : 0 < P.γh
  /-- The hospitalization rate is nonnegative. -/
  φs_nonneg : 0 ≤ P.φs
  /-- The symptomatic disease-induced death rate is nonnegative. -/
  δs_nonneg : 0 ≤ P.δs
  /-- The hospitalized disease-induced death rate is nonnegative. -/
  δh_nonneg : 0 ≤ P.δh

/-- Total exit rate `φs + γs + δs` from the symptomatic infectious class. -/
def piS (P : Params) : ℝ := P.φs + P.γs + P.δs

/-- Total exit rate `γh + δh` from the hospitalized class. -/
def piH (P : Params) : ℝ := P.γh + P.δh

/-- The standard incidence `(βa Iₐ + βs I_s + βh I_h) S / N` on the living population
`N = S + E + Iₐ + I_s + I_h + R`, for the state `x = (S, E, Iₐ, I_s, I_h, R)`. -/
noncomputable def incidence (P : Params) (x : Fin 6 → ℝ) : ℝ :=
  (P.βa * x 2 + P.βs * x 3 + P.βh * x 4) * x 0 / ∑ i, x i

/-- **Vector field of the model.** For the state `x = (S, E, Iₐ, I_s, I_h, R)` (`x 0 = S`,
`x 1 = E`, `x 2 = Iₐ`, `x 3 = I_s`, `x 4 = I_h`, `x 5 = R`), the right-hand side of

`S' = -λ`, `E' = λ - σE`, `Iₐ' = rσE - γa Iₐ`, `I_s' = (1 - r)σE - (φs + γs + δs) I_s`,
`I_h' = φs I_s - (γh + δh) I_h`, `R' = γa Iₐ + γs I_s + γh I_h`,

with the incidence `λ = (βa Iₐ + βs I_s + βh I_h) S / N`, the source's model (1). -/
noncomputable def field (P : Params) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-P.incidence x,
    P.incidence x - P.σ * x 1,
    P.r * P.σ * x 1 - P.γa * x 2,
    (1 - P.r) * P.σ * x 1 - P.piS * x 3,
    P.φs * x 3 - P.piH * x 4,
    P.γa * x 2 + P.γs * x 3 + P.γh * x 4]

/-- The new-infection matrix `F` in the infected order `(E, Iₐ, I_s, I_h)`, at a disease-free
equilibrium with susceptible fraction `s = S*/N*`: new infections enter the exposed class only,
at the rates `s βa`, `s βs` and `s βh` of the three infectious classes, so only the first row
is nonzero. -/
def newInfectionMatrix (P : Params) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, P.βa * s, P.βs * s, P.βh * s;
    0, 0, 0, 0;
    0, 0, 0, 0;
    0, 0, 0, 0]

/-- The transfer matrix `V` in the infected order `(E, Iₐ, I_s, I_h)`: the exit rates `σ`,
`γa`, `φs + γs + δs` and `γh + δh` on the diagonal, and the negated inflows `rσ` and
`(1 - r)σ` from the exposed class and `φs` from the symptomatic class. -/
def transferMatrix (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![P.σ, 0, 0, 0;
    (-(P.r * P.σ)), P.γa, 0, 0;
    (-((1 - P.r) * P.σ)), 0, P.piS, 0;
    0, 0, (-P.φs), P.piH]

/-- **Basic reproduction number** at a disease-free equilibrium with susceptible fraction
`s = S*/N*`: `R₀ = ρ(F V⁻¹)`, the `R0` of the next-generation construction. -/
noncomputable def R0 (P : Params) (s : ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (P.newInfectionMatrix s)
    P.transferMatrix

/-- The closed form `Rₐ + R_s + R_h` of the reproduction number at susceptible fraction
`s = S*/N*`, with `Rₐ = s βa r / γa`, `R_s = s βs (1 - r) / (φs + γs + δs)` and
`R_h = s βh (1 - r) φs / ((φs + γs + δs)(γh + δh))`. -/
noncomputable def R0Formula (P : Params) (s : ℝ) : ℝ :=
  P.βa * P.r / P.γa * s + P.βs * (1 - P.r) / P.piS * s +
    P.βh * (1 - P.r) * P.φs / (P.piS * P.piH) * s

/-- The right-hand side of the final-size relation for the initial state `x₀` and the limit
`S(∞)` of the susceptible class:
`R₀/N(0) · (S(0) - S(∞) + E(0)) + (1/N(0)) · (βa Iₐ(0)/γa + (βs + φs βh/(γh + δh)) I_s(0)/(φs +
γs + δs) + βh I_h(0)/(γh + δh))`, with `R₀` at susceptible fraction `1` and `N(0)` the initial
living population. -/
noncomputable def finalSizeBound (P : Params) (x₀ : Fin 6 → ℝ) (Sinf : ℝ) : ℝ :=
  P.R0 1 / (∑ i, x₀ i) * (x₀ 0 - Sinf + x₀ 1) +
    (P.βa / P.γa * x₀ 2 + (P.βs + P.φs * P.βh / P.piH) * x₀ 3 / P.piS +
      P.βh / P.piH * x₀ 4) / (∑ i, x₀ i)

end Params

open Params

/-- The disease-free state `(S*, 0, 0, 0, 0, R*)`; those with `S* > 0` form the continuum of
disease-free equilibria. -/
def diseaseFree (Sstar Rstar : ℝ) : Fin 6 → ℝ := ![Sstar, 0, 0, 0, 0, Rstar]

/-- **Reproduction number, global stability and final size with asymptomatic and hospitalized
classes** (Gumel, Iboi, Ngonghala and Elbasha, Theorems 2.2 and 2.3). Let the parameters be
admissible: `0 < r ≤ 1`, nonnegative hospitalization and disease-induced death rates, and every
other parameter positive. Then, in the infected order `(E, Iₐ, I_s, I_h)`:

1. at every susceptible fraction `s ≥ 0`, the next-generation reproduction number `ρ(F V⁻¹)` is
   `Rₐ + R_s + R_h`;
2. if `R₀ ≤ 1` at susceptible fraction `1`, then every forward integral curve of the field with
   nonnegative initial compartments and a positive initial susceptible class converges to a
   disease-free equilibrium `(S*, 0, 0, 0, 0, R*)` of the continuum, with `0 < S*`, `0 ≤ R*`
   and `S* + R* ≤ N(0)`;
3. every such curve has a limit `S(∞) > 0` of its susceptible class, and
   `ln(S(0)/S(∞)) ≥ finalSizeBound`, with equality when `δs = δh = 0`.

Parts 2 and 3 need the initial susceptible class to be positive: the disease-free states of the
continuum have `S* > 0`, and `ln(S(0)/S(∞))` needs `S(0) > 0`. Nonnegative initial compartments
with `S(0) > 0` put the curve in the source's invariant region, whose living population stays
at most `N(0)`.

Part 3 is Arino, Brauer, van den Driessche, Watmough and Wu's final-size inequality for a
non-increasing contact rate, in Section 5 just after their Theorem 5.1, applied to this model;
their Theorem 5.1 is the equality, which this part gives without disease-induced mortality.
Gumel, Iboi, Ngonghala and Elbasha's Theorem 2.3 prints the relation with `1/S(0)` in place of
`1/N(0)` and with `βs` in place of `βh`.

Sources: Gumel, Iboi, Ngonghala and Elbasha (2021), Section 2, Eqs. (2)-(4) and Theorems 2.2
and 2.3, for the model and parts 1 and 2; Arino, Brauer, van den Driessche, Watmough and Wu
(2007), Theorem 5.1 and the inequality after it in Section 5, for part 3. -/
theorem_wanted r0Formula_stability_and_finalSize (P : Params) (hP : P.Admissible) :
    (∀ s : ℝ, 0 ≤ s → P.R0 s = P.R0Formula s) ∧
    (P.R0 1 ≤ 1 → ∀ x : ℝ → Fin 6 → ℝ,
      IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) → (∀ i, 0 ≤ x 0 i) → 0 < x 0 0 →
      ∃ Sstar Rstar : ℝ, 0 < Sstar ∧ 0 ≤ Rstar ∧ Sstar + Rstar ≤ ∑ i, x 0 i ∧
        Tendsto x atTop (𝓝 (diseaseFree Sstar Rstar))) ∧
    (∀ x : ℝ → Fin 6 → ℝ,
      IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) → (∀ i, 0 ≤ x 0 i) → 0 < x 0 0 →
      ∃ Sinf : ℝ, 0 < Sinf ∧ Tendsto (fun t => x t 0) atTop (𝓝 Sinf) ∧
        P.finalSizeBound (x 0) Sinf ≤ Real.log (x 0 0 / Sinf) ∧
        (P.δs = 0 → P.δh = 0 → Real.log (x 0 0 / Sinf) = P.finalSizeBound (x 0) Sinf))

end WantedExt.Biology.Epidemiology.AsymptomaticHospitalizedSEIRWanted
