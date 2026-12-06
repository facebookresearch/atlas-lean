/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Goodwin operon dynamics with state-dependent delays

Threshold and differential-equation predicates, delay bounds, and Goodwin specializations.
-/

@[expose] public section

namespace WantedExt.Biology.GoodwinOperonWanted

open MeasureTheory Set

/-- Free-operator fractions for repressible or inducible operons, with real Hill exponent. -/
def IsFeedback (f : ℝ → ℝ) (K K₁ n : ℝ) : Prop :=
  0 ≤ K₁ ∧ 1 < n ∧
    ((K₁ < K ∧ ∀ x : ℝ, 0 ≤ x →
      f x = (1 + K₁ * Real.rpow x n) / (1 + K * Real.rpow x n)) ∨
    (1 < K ∧ ∀ x : ℝ, 0 ≤ x →
      f x = (1 + K₁ * Real.rpow x n) / (K + K₁ * Real.rpow x n)))

/-- The implicit transcription and translation thresholds, including interval integrability. -/
def HasThresholdDelays (aM aI : ℝ) (vM vI M E τM τI : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    IntervalIntegrable (fun s => vM (E s)) volume (t - τM t) t ∧
    aM = ∫ s in (t - τM t)..t, vM (E s) ∧
    IntervalIntegrable (fun s => vI (M s)) volume (t - τI t) t ∧
    aI = ∫ s in (t - τI t)..t, vI (M s)

/-- State-dependent Goodwin dynamics, with dilution and right derivatives for nonnegative time. -/
def HasDynamics (μ βM βI βE γM γI γE : ℝ)
    (vM vI f M I E τM τI : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt M
      (βM * Real.exp (-μ * τM t) * (vM (E t) / vM (E (t - τM t))) *
        f (E (t - τM t)) - (γM + μ) * M t) (Ici t) t ∧
    HasDerivWithinAt I
      (βI * Real.exp (-μ * τI t) * (vI (M t) / vI (M (t - τI t))) *
        M (t - τI t) - (γI + μ) * I t) (Ici t) t ∧
    HasDerivWithinAt E (βE * I t - (γE + μ) * E t) (Ici t) t

/-- Goodwin dynamics without growth dilution, retaining the two input delays. -/
def HasGoodwinDynamics (βM βI βE γM γI γE : ℝ)
    (f M I E τM τI : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt M (βM * f (E (t - τM t)) - γM * M t) (Ici t) t ∧
    HasDerivWithinAt I (βI * M (t - τI t) - γI * I t) (Ici t) t ∧
    HasDerivWithinAt E (βE * I t - γE * E t) (Ici t) t

/-- **Goodwin operon model with state-dependent transcription and translation delays.**
`HasThresholdDelays` and `HasDynamics` specify the threshold integrals and all three ODEs;
`IsFeedback` supplies either free-operator fraction with real exponent `n > 1`.
Nonnegative histories are defined on all real times, including the delayed inputs.
The binding parameter `K₁` is nonnegative, as appropriate for the operator fractions;
interval integrability makes the threshold integrals meaningful, and delays are causal.
Production and degradation parameters are unrestricted because the stated reductions and
bounds require no additional sign assumptions on them.

Positive lower and upper velocity bounds give both delay bounds. Constant positive
velocities give positive constant delays `aM / cM`, `aI / cI` and velocity ratios one.
With zero growth the dynamics are exactly the constant-delay Goodwin equations, with
`γX + μ = γX`. Independently, setting the delays in `HasGoodwinDynamics` to zero gives
the instantaneous model with `F = βM * f`; this last specialization uses no zero-length
threshold condition.

Source: T. Gedeon, A. R. Humphries, M. C. Mackey, H.-O. Walther and Z. Wang,
"Operon dynamics with state dependent transcription and/or translation delays",
J. Math. Biol. 84 (2022), article 2, Sections 2.1–2.5, Equations (2.1)–(2.22), Table 1,
https://doi.org/10.1007/s00285-021-01693-0. -/
theorem_wanted goodwinOperon_model_and_reductions
    (μ βM βI βE γM γI γE aM aI K K₁ n : ℝ)
    (vM vI f M I E τM τI : ℝ → ℝ)
    (hμ : 0 ≤ μ) (haM : 0 < aM) (haI : 0 < aI)
    (hconcentrations : ∀ t : ℝ, 0 ≤ M t ∧ 0 ≤ I t ∧ 0 ≤ E t)
    (hfeedback : IsFeedback f K K₁ n)
    (hvelocities : ∀ x : ℝ, 0 ≤ x → 0 < vM x ∧ 0 < vI x)
    (hcausal : ∀ t : ℝ, 0 ≤ t → 0 ≤ τM t ∧ 0 ≤ τI t)
    (hthresholds : HasThresholdDelays aM aI vM vI M E τM τI) :
    (∀ vMmin vMmax vImin vImax : ℝ,
      0 < vMmin → 0 < vImin →
      (∀ x : ℝ, 0 ≤ x → vMmin ≤ vM x ∧ vM x ≤ vMmax) →
      (∀ x : ℝ, 0 ≤ x → vImin ≤ vI x ∧ vI x ≤ vImax) →
      ∀ t : ℝ, 0 ≤ t →
        aM / vMmax ≤ τM t ∧ τM t ≤ aM / vMmin ∧
        aI / vImax ≤ τI t ∧ τI t ≤ aI / vImin) ∧
    (∀ cM cI : ℝ, 0 < cM → 0 < cI →
      (∀ x : ℝ, 0 ≤ x → vM x = cM) →
      (∀ x : ℝ, 0 ≤ x → vI x = cI) →
      (∀ t : ℝ, 0 ≤ t →
        τM t = aM / cM ∧ τI t = aI / cI ∧ 0 < τM t ∧ 0 < τI t ∧
        vM (E t) / vM (E (t - τM t)) = 1 ∧
        vI (M t) / vI (M (t - τI t)) = 1) ∧
      (μ = 0 →
        (γM + μ = γM ∧ γI + μ = γI ∧ γE + μ = γE) ∧
        (HasDynamics μ βM βI βE γM γI γE vM vI f M I E τM τI ↔
          HasGoodwinDynamics βM βI βE γM γI γE f M I E
            (fun _ => aM / cM) (fun _ => aI / cI)))) ∧
    (HasGoodwinDynamics βM βI βE γM γI γE f M I E (fun _ => 0) (fun _ => 0) ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt M ((fun x => βM * f x) (E t) - γM * M t) (Ici t) t ∧
        HasDerivWithinAt I (βI * M t - γI * I t) (Ici t) t ∧
        HasDerivWithinAt E (βE * I t - γE * E t) (Ici t) t)

end WantedExt.Biology.GoodwinOperonWanted
