/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Positive equilibrium of the infection-age HIV model

Virus-to-cell and cell-to-cell transmission with logistic proliferation.
-/

@[expose] public section

namespace WantedExt.Biology.InfectionAgeHIVEquilibriumWanted

open MeasureTheory

/-- Parameters of the infection-age HIV model: source `Λ`, death `μ` of uninfected
cells, logistic proliferation `r, K`, infection rates `β₁` (virus-to-cell) and `β₂`
(cell-to-cell), death `σ` of infected cells, burst size `N`, viral clearance `c`,
eclipse period `τ` and peak infectivity `β⋆`. -/
structure Params where
  source : ℝ
  deathU : ℝ
  prolif : ℝ
  capacity : ℝ
  betaV : ℝ
  betaC : ℝ
  deathI : ℝ
  burst : ℝ
  clear : ℝ
  eclipse : ℝ
  betaStar : ℝ

namespace Params

/-- Positivity of all parameters, with the infectivity normalization
`β⋆ = σ e^{στ}` (equivalent to `∫ β(a) e^{-σa} = 1` for the step `β` below). -/
structure Admissible (q : Params) : Prop where
  source_pos : 0 < q.source
  deathU_pos : 0 < q.deathU
  prolif_pos : 0 < q.prolif
  capacity_pos : 0 < q.capacity
  betaV_pos : 0 < q.betaV
  betaC_pos : 0 < q.betaC
  deathI_pos : 0 < q.deathI
  burst_pos : 0 < q.burst
  clear_pos : 0 < q.clear
  eclipse_pos : 0 < q.eclipse
  betaStar_eq : q.betaStar = q.deathI * Real.exp (q.deathI * q.eclipse)

/-- Age-dependent infectivity: `β⋆` for age at least `τ`, otherwise `0`. -/
noncomputable def infectivity (q : Params) (a : ℝ) : ℝ :=
  if q.eclipse ≤ a then q.betaStar else 0

/-- Combined transmission `P = N β₁ + c β₂`. -/
noncomputable def P (q : Params) : ℝ := q.burst * q.betaV + q.clear * q.betaC

/-- Threshold `Q = K P (Λ P + c (r - μ)) - c² r`. -/
noncomputable def Q (q : Params) : ℝ :=
  q.capacity * P q * (q.source * P q + q.clear * (q.prolif - q.deathU)) -
    q.clear ^ 2 * q.prolif

/-- Total infected load `∫₀^∞ i(a) da`. -/
noncomputable def totalLoad (i : ℝ → ℝ) : ℝ := ∫ a in Set.Ioi (0 : ℝ), i a ∂volume

/-- Infectivity-weighted load `∫₀^∞ β(a) i(a) da`. -/
noncomputable def weightedLoad (q : Params) (i : ℝ → ℝ) : ℝ :=
  ∫ a in Set.Ioi (0 : ℝ), q.infectivity a * i a ∂volume

/-- Steady state of the model: `L¹` age profile, continuous on `[0, ∞)`,
satisfying `di/da = -σ i` for `a > 0`, the boundary condition
`i(0) = β₁ T V + β₂ T ∫ β i`, and the stationary `T` and `V` equations.
Integrability and continuity supply the source's `L¹₊` and trace regularity. -/
def IsEquilibrium (q : Params) (T V : ℝ) (i : ℝ → ℝ) : Prop :=
  IntegrableOn i (Set.Ioi (0 : ℝ)) volume ∧
  IntegrableOn (fun a => q.infectivity a * i a) (Set.Ioi (0 : ℝ)) volume ∧
  ContinuousOn i (Set.Ici (0 : ℝ)) ∧
  (∀ a, 0 < a → HasDerivAt i (-q.deathI * i a) a) ∧
  i 0 = q.betaV * T * V + q.betaC * T * weightedLoad q i ∧
  q.source - q.deathU * T + q.prolif * T * (1 - (T + totalLoad i) / q.capacity)
    - q.betaV * T * V - q.betaC * T * totalLoad i = 0 ∧
  q.burst * q.deathI * totalLoad i - q.clear * V = 0

/-- Positive steady state: positive `T` and `V`, nonnegative profile with positive mass. -/
def IsPositiveEquilibrium (q : Params) (T V : ℝ) (i : ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < V ∧ (∀ a, 0 ≤ a → 0 ≤ i a) ∧ 0 < totalLoad i ∧ IsEquilibrium q T V i

end Params

open Params

/-- **Positive equilibrium of the infection-age HIV model.** With `P = N β₁ + c β₂` and
`Q = K P (Λ P + c (r - μ)) - c² r`, there is a positive equilibrium if and only if
`Q > 0`; it is then unique, with `T̄ = c / P`,
`∫ ī = Q / (P (K (N σ β₁ + c β₂) + c r))`, `V̄ = N σ / c · ∫ ī`, and
`ī(a) = C e^{-σa}` for some `C > 0`. Since `P` does not involve `τ`, `T̄` is
independent of the eclipse period. Uniqueness of the age profile is on the physical age
domain `[0, ∞)`; the profile is unconstrained at negative ages. The `L¹` and continuity
hypotheses supply the source's `i₀ ∈ L¹₊` regularity for the steady profile.

Sources: X. Zhang, Z. Liu, "Bifurcation Analysis of an Age Structured HIV Infection Model
with Both Virus-to-Cell and Cell-to-Cell Transmissions", Int. J. Bifurcation Chaos 28
(2018), 1850109, https://doi.org/10.1142/s0218127418501092; arXiv:1711.02739, Section 1
(model and Assumption 1.1), Section 2.1 (rescaling) and Section 2.2 (existence of
equilibria), https://doi.org/10.48550/arXiv.1711.02739. -/
public theorem_wanted exists_unique_positive_equilibrium_iff_Q_pos (q : Params)
    (hq : q.Admissible) :
    ((∃ T V i, IsPositiveEquilibrium q T V i) ↔ Q q > 0) ∧
    (∀ T V i, IsPositiveEquilibrium q T V i →
      T = q.clear / P q ∧
      totalLoad i = Q q / (P q * (q.capacity *
        (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif)) ∧
      V = q.burst * q.deathI / q.clear * totalLoad i ∧
      ∃ C : ℝ, 0 < C ∧ ∀ a, 0 ≤ a → i a = C * Real.exp (-q.deathI * a)) ∧
    ∀ T₁ V₁ i₁ T₂ V₂ i₂, IsPositiveEquilibrium q T₁ V₁ i₁ →
      IsPositiveEquilibrium q T₂ V₂ i₂ → T₁ = T₂ ∧ V₁ = V₂ ∧ Set.EqOn i₁ i₂ (Set.Ici 0)

end WantedExt.Biology.InfectionAgeHIVEquilibriumWanted
