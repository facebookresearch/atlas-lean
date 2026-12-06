/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Viable and no-effort sets for SIR dynamics with an ICU constraint -/

@[expose] public section

namespace WantedExt.Biology.SIRICUViabilityWanted

open Set MeasureTheory

def triangle : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- The two coordinates of a control are transmission and vaccination rates.
Controls and their bounds are interpreted modulo Lebesgue-null sets on positive times. -/
def AdmissibleControl (bMin bMax vMax : ℝ) (c : ℝ → ℝ × ℝ) : Prop :=
  AEMeasurable c (volume.restrict (Ioi 0)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      (c t).1 ∈ Icc bMin bMax ∧ (c t).2 ∈ Icc 0 vMax

/-- A Carathéodory solution: local absolute continuity, prescribed initial state,
and the controlled normalized SIR equations almost everywhere. -/
def IsControlledSolution (γ : ℝ) (c : ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ)
    (x : ℝ → ℝ × ℝ) : Prop :=
  x 0 = x₀ ∧
    (∀ T : ℝ, 0 ≤ T →
      AbsolutelyContinuousOnInterval (fun t => (x t).1) 0 T ∧
        AbsolutelyContinuousOnInterval (fun t => (x t).2) 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      HasDerivAt (fun u => (x u).1)
        (-(c t).1 * (x t).1 * (x t).2 - (c t).2 * (x t).1) t ∧
      HasDerivAt (fun u => (x u).2)
        ((c t).1 * (x t).1 * (x t).2 - γ * (x t).2) t

def SafeTrajectory (iM : ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → x t ∈ triangle ∧ (x t).2 ≤ iM

/-- Existence is required so that safety cannot hold merely because there is no solution. -/
def ControlIsSafe (γ iM : ℝ) (c : ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ) : Prop :=
  (∃ x : ℝ → ℝ × ℝ, IsControlledSolution γ c x₀ x) ∧
    ∀ x : ℝ → ℝ × ℝ, IsControlledSolution γ c x₀ x → SafeTrajectory iM x

def viableSet (γ bMin bMax vMax iM : ℝ) : Set (ℝ × ℝ) :=
  {x₀ | x₀ ∈ triangle ∧
    ∃ c : ℝ → ℝ × ℝ, AdmissibleControl bMin bMax vMax c ∧
      ∃ x : ℝ → ℝ × ℝ, IsControlledSolution γ c x₀ x ∧ SafeTrajectory iM x}

def allControlSet (γ bMin bMax vMax iM : ℝ) : Set (ℝ × ℝ) :=
  {x₀ | x₀ ∈ triangle ∧
    ∀ c : ℝ → ℝ × ℝ, AdmissibleControl bMin bMax vMax c → ControlIsSafe γ iM c x₀}

def noEffortSet (β γ iM : ℝ) : Set (ℝ × ℝ) :=
  {x₀ | x₀ ∈ triangle ∧ ControlIsSafe γ iM (fun _ => (β, 0)) x₀}

def boundarySubgraph (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ triangle ∧ x.2 ≤ f x.1}

noncomputable def boundaryExpression (β γ iM s : ℝ) : ℝ :=
  iM - s + γ / β + (γ / β) * Real.log (β * s / γ)

noncomputable def noEffortBoundary (β γ iM s : ℝ) : ℝ :=
  if s ≤ γ / β then iM else max 0 (boundaryExpression β γ iM s)

noncomputable def transmissionBoundary (βStar γ iM sM s : ℝ) : ℝ :=
  if s ≤ γ / βStar then iM
  else if s < sM then boundaryExpression βStar γ iM s else 0

noncomputable def vaccinationEquation (β γ vM iM s i : ℝ) : ℝ :=
  s + i - γ / β - iM + (vM / β) * Real.log (i / iM) -
    (γ / β) * Real.log (β * s / γ)

/-- Characterization of the no-effort, maximal forward invariant, and viable sets
for normalized SIR dynamics under an ICU capacity constraint. Vaccination uses
transmission rate `β` and rates in `[0, vM]`; transmission reduction uses rates
in `[βStar, β]` and zero vaccination. Both models have the same no-effort and
all-control set. Transmission viability has the truncated strongest-reduction
boundary, with its unique root above the herd-immunity threshold. For positive
maximal vaccination, the viable boundary is the unique positive solution of the
first-integral equation and lies on a maximal-vaccination trajectory reaching
`(γ / β, iM)`.

The vaccination source permits `vM = 0`. Its positive-root description for every
`s > γ / β` requires `vM > 0`; at `vM = 0` the viable boundary instead equals the
truncated no-effort boundary. The zero-infection edge of the closed triangle is
included, even where the untruncated boundary expression is negative.

Sources: F. Avram, L. Freddi, D. Goreac, "Optimal Control of a SIR Epidemic With
ICU Constraints and Target Objectives", Section 2,
https://doi.org/10.48550/arXiv.2108.10589;
M. Della Rossa, L. Freddi, D. Goreac, "Optimality of vaccination for an SIR
epidemic with an ICU constraint", Sections 2 and 3.1 (Theorem 3.5),
https://doi.org/10.48550/arXiv.2407.08425. -/
public theorem_wanted sir_icu_set_characterizations (β βStar γ vM iM : ℝ)
    (hγ : 0 < γ) (hβStar : 0 < βStar) (hβStarβ : βStar < β)
    (hvM : 0 ≤ vM) (hiM : 0 < iM) (hiM_one : iM ≤ 1) :
    (allControlSet γ β β vM iM = noEffortSet β γ iM ∧
      allControlSet γ βStar β 0 iM = noEffortSet β γ iM ∧
      noEffortSet β γ iM = boundarySubgraph (noEffortBoundary β γ iM)) ∧
    (∃ sM : ℝ, γ / βStar < sM ∧ boundaryExpression βStar γ iM sM = 0 ∧
      (∀ r : ℝ, γ / βStar < r → boundaryExpression βStar γ iM r = 0 → r = sM) ∧
      transmissionBoundary βStar γ iM sM = noEffortBoundary βStar γ iM ∧
      viableSet γ βStar β 0 iM =
        boundarySubgraph (transmissionBoundary βStar γ iM sM)) ∧
    (∃ ΓB : ℝ → ℝ,
      (∀ s : ℝ, 0 ≤ s → s ≤ γ / β → ΓB s = iM) ∧
      (vM = 0 → ∀ s : ℝ, 0 ≤ s → ΓB s = noEffortBoundary β γ iM s) ∧
      (0 < vM → ∀ s : ℝ, γ / β < s →
        0 < ΓB s ∧ ΓB s < iM ∧ vaccinationEquation β γ vM iM s (ΓB s) = 0 ∧
        (∀ i : ℝ, 0 < i → vaccinationEquation β γ vM iM s i = 0 → i = ΓB s) ∧
        ∃ τ : ℝ, 0 < τ ∧ ∃ x : ℝ → ℝ × ℝ,
          IsControlledSolution γ (fun _ => (β, vM)) (s, ΓB s) x ∧
            x τ = (γ / β, iM)) ∧
      viableSet γ β β vM iM = boundarySubgraph ΓB)

end WantedExt.Biology.SIRICUViabilityWanted
