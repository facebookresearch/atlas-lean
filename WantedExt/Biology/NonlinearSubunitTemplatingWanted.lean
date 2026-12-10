/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.PrionStrainParams
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Local stability under nonlinear subunit templating -/

@[expose] public section

namespace WantedExt.Biology.NonlinearSubunitTemplatingWanted

open Filter
open scoped Topology

/-- Single-strain aggregation parameters, with templating, reversion and subunit degradation. -/
structure TemplateParams extends PrionCompetitiveExclusionWanted.Params 0 where
  rho : ℝ
  omega : ℝ
  delta : ℝ

/-- Normal monomers, misfolded subunits, aggregate number and aggregate mass: `(V, S, U, P)`. -/
abbrev TemplateState := ℝ × ℝ × ℝ × ℝ

/-- The physical state space `X = {V, S, U, P - x₀ U ≥ 0}`. -/
def physicalStates (p : TemplateParams) : Set TemplateState :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2.1 ∧
    0 ≤ z.2.2.2 - p.x 0 * z.2.2.1}

/-- The vector field of the template-assistance model (System (9) of Lemarre, Pujo-Menjouet and
Sindi, J. Math. Biol. 78 (2019)) at `(V, S, U, P)`:
`(λ - γV - ρVf(S) + ωS, ρVf(S) - (ω + δ)S - τSU + βx₀²U, βP - (μ + 2βx₀)U, τSU - βx₀²U - μP)`,
where `τ, β, μ, x₀` are the single strain's recruitment, breakage, clearance and nucleus-size
parameters. -/
noncomputable def templateField (p : TemplateParams) (f : ℝ → ℝ)
    (z : TemplateState) : TemplateState :=
  let V := z.1
  let S := z.2.1
  let U := z.2.2.1
  let P := z.2.2.2
  (p.lambda - p.gamma * V - p.rho * V * f S + p.omega * S,
    p.rho * V * f S - (p.omega + p.delta) * S - p.tau 0 * S * U +
      p.beta 0 * p.x 0 ^ 2 * U,
    p.beta 0 * P - (p.mu 0 + 2 * p.beta 0 * p.x 0) * U,
    p.tau 0 * S * U - p.beta 0 * p.x 0 ^ 2 * U - p.mu 0 * P)

/-- The disease-free state `(λ / γ, 0, 0, 0)`. -/
noncomputable def templateDiseaseFree (p : TemplateParams) : TemplateState :=
  (p.lambda / p.gamma, 0, 0, 0)

/-- A solution on `I` that stays in the physical state space; derivatives are taken within `I`. -/
def IsPhysicalSolutionOn (p : TemplateParams) (f : ℝ → ℝ)
    (z : ℝ → TemplateState) (I : Set ℝ) : Prop :=
  IsIntegralCurveOn z (fun _ => templateField p f) I ∧
    ∀ t ∈ I, z t ∈ physicalStates p

/-- Lyapunov stability on `X`, including forward existence near `e`. Stability tests every
finite forward solution segment, so it does not disregard solutions with finite lifetimes. -/
def IsTemplateLyapunovStable (p : TemplateParams) (f : ℝ → ℝ)
    (e : TemplateState) : Prop :=
  (∃ r > 0, ∀ z₀ ∈ physicalStates p, dist z₀ e < r →
    ∃ z : ℝ → TemplateState, z 0 = z₀ ∧ IsPhysicalSolutionOn p f z (Set.Ici 0)) ∧
  ∀ ε > 0, ∃ η > 0, ∀ T > 0, ∀ z : ℝ → TemplateState,
    IsPhysicalSolutionOn p f z (Set.Icc 0 T) → dist (z 0) e < η →
      ∀ t ∈ Set.Icc 0 T, dist (z t) e < ε

/-- An equilibrium in `X` that is Lyapunov stable and attracts every sufficiently nearby
physical forward solution. Nearby forward existence is part of Lyapunov stability. -/
def IsTemplateLocallyAsymptoticallyStable (p : TemplateParams) (f : ℝ → ℝ)
    (e : TemplateState) : Prop :=
  e ∈ physicalStates p ∧ templateField p f e = 0 ∧
    IsTemplateLyapunovStable p f e ∧
    ∃ r > 0, ∀ z : ℝ → TemplateState,
      IsPhysicalSolutionOn p f z (Set.Ici 0) → dist (z 0) e < r →
        Tendsto z atTop (𝓝 e)

/-- Arbitrarily close physical initial states have a forward solution segment that leaves
one fixed neighborhood of `e`. This is failure of Lyapunov stability, witnessed in finite time. -/
def IsTemplateUnstable (p : TemplateParams) (f : ℝ → ℝ)
    (e : TemplateState) : Prop :=
  ∃ ε > 0, ∀ η > 0, ∃ T > 0, ∃ z : ℝ → TemplateState,
    IsPhysicalSolutionOn p f z (Set.Icc 0 T) ∧ dist (z 0) e < η ∧ ε ≤ dist (z T) e

/-- **Local stability of the disease-free state under nonlinear subunit templating.**
For positive parameters and a nonnegative `C¹` templating function on `[0, ∞)` vanishing at
zero, `(λ / γ, 0, 0, 0)` is an equilibrium. It is locally asymptotically stable when
`(λ / γ) f'(0) < (ω + δ) / ρ`, and unstable under the reverse strict inequality.
If `f'(0) = 0`, it is Lyapunov stable for every positive parameter choice.

Stability is relative to `X = {V, S, U, P - x₀ U ≥ 0}`. The derivative at zero is the right
boundary derivative `derivWithin f (Set.Ici 0) 0`; no regularity at negative subunit
concentrations is imposed. Index `0` selects the prerequisite's single strain. No conclusion
is asserted at equality. Nearby forward existence is included in the stability predicates.

Source: P. Lemarre, L. Pujo-Menjouet and S. S. Sindi, "Generalizing a mathematical model of
prion aggregation allows strain coexistence and co-stability by including a novel misfolded
species", Journal of Mathematical Biology 78 (2019), 465–495, Section 3, System (9),
Proposition 1. https://doi.org/10.1007/s00285-018-1280-4 -/
theorem_wanted diseaseFree_local_stability (p : TemplateParams) (f : ℝ → ℝ)
    (hLambda : 0 < p.lambda) (hGamma : 0 < p.gamma)
    (hRho : 0 < p.rho) (hOmega : 0 < p.omega) (hDelta : 0 < p.delta)
    (hTau : 0 < p.tau 0) (hBeta : 0 < p.beta 0)
    (hMu : 0 < p.mu 0) (hNucleus : 0 < p.x 0)
    (hRegular : ContDiffOn ℝ 1 f (Set.Ici 0))
    (hNonnegative : ∀ S ∈ Set.Ici (0 : ℝ), 0 ≤ f S) (hZero : f 0 = 0) :
    (templateDiseaseFree p ∈ physicalStates p ∧
      templateField p f (templateDiseaseFree p) = 0) ∧
    (p.lambda / p.gamma * derivWithin f (Set.Ici 0) 0 < (p.omega + p.delta) / p.rho →
      IsTemplateLocallyAsymptoticallyStable p f (templateDiseaseFree p)) ∧
    ((p.omega + p.delta) / p.rho < p.lambda / p.gamma * derivWithin f (Set.Ici 0) 0 →
      IsTemplateUnstable p f (templateDiseaseFree p)) ∧
    (derivWithin f (Set.Ici 0) 0 = 0 →
      IsTemplateLyapunovStable p f (templateDiseaseFree p))

end WantedExt.Biology.NonlinearSubunitTemplatingWanted
