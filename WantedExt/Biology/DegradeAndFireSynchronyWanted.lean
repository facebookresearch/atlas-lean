/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Delay-dependent stability of synchrony in degrade-and-fire oscillators

The return section is taken immediately before the reference oscillator fires. A population
has `n + 2` oscillators, so all population sizes at least two are represented. The activator
flow solves `Ȧ = m - β * A`; each repressor decreases at unit speed and resets at zero to
`R + ν * A(t - τ)`. The reset equations and the return map follow Fernandez–Tanzi, §2.2.4.
-/

@[expose] public section

namespace WantedExt.Biology.DegradeAndFireSynchronyWanted

open Filter Topology

/-- The effective reset intercept `Rτ = R + ν (1 + βτ − e^{βτ}) / β²`, Fernandez–Tanzi (10). -/
noncomputable def Rtau (R β ν τ : ℝ) : ℝ :=
  R + ν * (1 + β * τ - Real.exp (β * τ)) / β ^ 2

/-- The effective feedback strength `ντ = ν e^{βτ}`, Fernandez–Tanzi (10). -/
noncomputable def nutau (β ν τ : ℝ) : ℝ :=
  ν * Real.exp (β * τ)

/-- `A₀(τ) = (1 − (1 + βτ) e^{−βτ}) / β²`, the lower end of the domain `A ≥ A₀(τ)` of the
scalar return map, Fernandez–Tanzi §3.1. -/
noncomputable def Alow (β τ : ℝ) : ℝ :=
  (1 - (1 + β * τ) * Real.exp (-β * τ)) / β ^ 2

/-- `Aτ = Rτ / (β − ντ)`, with `Rτ = R + ν (1 + βτ − e^{βτ}) / β²` and `ντ = ν e^{βτ}`, the
upper end of the interval `[A₀(τ), Aτ]` of Fernandez–Tanzi §3.1. -/
noncomputable def Ahigh (R β ν τ : ℝ) : ℝ :=
  Rtau R β ν τ / (β - nutau β ν τ)

/-- Activator return map on the synchronized subspace, Fernandez–Tanzi §3.1. -/
noncomputable def F1 (R β ν τ : ℝ) (A : ℝ) : ℝ :=
  1 / β ^ 2 + (A * (1 - nutau β ν τ / β) - Rtau R β ν τ / β - 1 / β ^ 2) *
    Real.exp (-β * (Rtau R β ν τ + nutau β ν τ * A))

/-- The fixed point lies in the invariant interval, attracts every initial value in the
full domain `A ≥ A₀(τ)`, and is the only fixed point in that full domain. -/
def IsF1FixedPoint (R β ν τ AFP : ℝ) : Prop :=
  AFP ∈ Set.Icc (Alow β τ) (Ahigh R β ν τ) ∧
  Function.IsFixedPt (F1 R β ν τ) AFP ∧
  (∀ A ∈ Set.Ici (Alow β τ),
    Tendsto (fun k : ℕ => (F1 R β ν τ)^[k] A) atTop (𝓝 AFP)) ∧
  ∀ B ∈ Set.Ici (Alow β τ), Function.IsFixedPt (F1 R β ν τ) B → B = AFP

/-- Variation-of-constants solution of `Ȧ = m - β * A`, Fernandez–Tanzi (3). -/
noncomputable def flowFwd (m : ℝ → ℝ) (β t A : ℝ) : ℝ :=
  (A + ∫ s in (0)..t, Real.exp (β * s) * m s) * Real.exp (-β * t)

/-- Backward activator reconstruction when `m(-s) = m₀ + s`, Fernandez–Tanzi (4). -/
noncomputable def flowBack (m₀ β t A : ℝ) : ℝ :=
  (A - ∫ s in (0)..t, Real.exp (-β * s) * (m₀ + s)) * Real.exp (β * t)

/-- Mean repressor during one return: unit degradation plus the resets of oscillators
whose first firing times `xᵢ` have passed. Values at firings use the left limit. -/
noncomputable def meanTraj (n : ℕ) (x resets : Fin (n + 2) → ℝ) (s : ℝ) : ℝ :=
  (∑ i, x i) / ((n : ℝ) + 2) - s +
    (∑ j ∈ Finset.univ.filter (fun j => x j < s), resets j) / ((n : ℝ) + 2)

/-- Activator at signed time `s`, reconstructed backward before the section and propagated
forward afterward, Fernandez–Tanzi (3)–(4). -/
noncomputable def actVal (β : ℝ) (n : ℕ) (x : Fin (n + 2) → ℝ) (A : ℝ)
    (resets : Fin (n + 2) → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then flowBack ((∑ i, x i) / ((n : ℝ) + 2)) β (-s) A
  else flowFwd (meanTraj n x resets) β s A

/-- Resets satisfy `rᵢ = R + ν * A(xᵢ - τ)`. On the admissible return section these
chronological equations determine the trajectory. The default outside their existence
domain is `R`; local stability concerns only admissible trajectories. -/
noncomputable def chosenResets (R β ν τ : ℝ) (n : ℕ) (x : Fin (n + 2) → ℝ) (A : ℝ) :
    Fin (n + 2) → ℝ := by
  classical
  exact if h : ∃ resets : Fin (n + 2) → ℝ,
      ∀ i, resets i = R + ν * actVal β n x A resets (x i - τ)
    then Classical.choose h else fun _ => R

/-- The return map `F_N`, Fernandez–Tanzi (9), at the next firing of the reference
oscillator. Simultaneously firing coordinates remain zero on the section. -/
noncomputable def returnMap (R β ν τ : ℝ) (n : ℕ) (p : (Fin (n + 2) → ℝ) × ℝ) :
    (Fin (n + 2) → ℝ) × ℝ :=
  let resets := chosenResets R β ν τ n p.1 p.2
  let tR := R + ν * actVal β n p.1 p.2 resets (-τ)
  let x' : Fin (n + 2) → ℝ := fun i =>
    if i = Fin.last (n + 1) then 0
    else p.1 i + ν *
      (actVal β n p.1 p.2 resets (p.1 i - τ) - actVal β n p.1 p.2 resets (-τ))
  (x', flowFwd (meanTraj n p.1 resets) β tR p.2)

/-- `Amax = R / (β − ν)`, the activator bound of the region `Q = [0, R + ν Amax]^N × [0, Amax]`
of Fernandez–Tanzi (6). -/
noncomputable def Amax (R β ν : ℝ) : ℝ :=
  R / (β - ν)

/-- Nonnegative return-section data satisfying the source's sufficient well-posedness
condition (5) and invariant-region convention `Q` from §2.2.2. Since the reference coordinate
is zero, `max x + min x < R - τ` reduces to `xᵢ < R - τ` for every coordinate. This also
bounds the reconstructed past repressors by `R`, hence by the repressor upper bound in `Q`.
The integral bound and history bounds keep the past activator in `[0, Amax]`. -/
def sectionSet (R β ν τ : ℝ) (n : ℕ) : Set ((Fin (n + 2) → ℝ) × ℝ) :=
  {p | p.1 (Fin.last (n + 1)) = 0 ∧
    (∀ i, 0 ≤ p.1 i ∧ p.1 i < R - τ) ∧ 0 ≤ p.2 ∧
    (∫ s in (0)..τ, Real.exp (-β * s) * ((∑ i, p.1 i) / ((n : ℝ) + 2) + s)) ≤ p.2 ∧
    ∀ s ∈ Set.Icc (0 : ℝ) τ,
      flowBack ((∑ i, p.1 i) / ((n : ℝ) + 2)) β s p.2 ∈ Set.Icc 0 (Amax R β ν)}

/-- Synchronized section point, immediately before the common firing. -/
def syncFP (n : ℕ) (AFP : ℝ) : (Fin (n + 2) → ℝ) × ℝ :=
  ((fun _ => 0), AFP)

/-- Lyapunov stability relative to `D`, including admissibility of every iterate.
On section states the standard product metric is the maximum of the repressor sup distance
and the activator distance, as in the source's norm convention. -/
def IsLyapunovStable {S : Type*} [MetricSpace S] (F : S → S) (fp : S) (D : Set S) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ p ∈ D, dist p fp < δ →
    ∀ k : ℕ, F^[k] p ∈ D ∧ dist (F^[k] p) fp < ε

/-- Local attraction within `D`, with all iterates remaining admissible. -/
def IsLocallyAttracting {S : Type*} [MetricSpace S] (F : S → S) (fp : S)
    (D : Set S) : Prop :=
  ∃ δ > 0, ∀ p ∈ D, dist p fp < δ →
    (∀ k : ℕ, F^[k] p ∈ D) ∧ Tendsto (fun k : ℕ => F^[k] p) atTop (𝓝 fp)

/-- Local asymptotic stability is Lyapunov stability together with local attraction. -/
def IsLocallyAsymptoticallyStable {S : Type*} [MetricSpace S] (F : S → S)
    (fp : S) (D : Set S) : Prop :=
  IsLyapunovStable F fp D ∧ IsLocallyAttracting F fp D

/-- **Fernandez–Tanzi, Proposition 3.1.** For `R, β, ν > 0`, `ν < β`, and delay
`0 ≤ τ < R`, condition (C), `Rτ > 0` and `ντ < β`, gives a unique scalar fixed point
in `[A₀(τ), Aτ]` attracting the full domain `[A₀(τ), ∞)`.
Under (O), `ν < β / (1 + β * R)`, its synchronized population fixed point is unstable at
zero delay for every `N ≥ 2`. There is a single `τ₀ > 0`, chosen before both the delay and
population size, for which (C) and local asymptotic stability hold for every
`0 < τ < τ₀` and every `N ≥ 2`. Admissible section data and preservation of admissibility
follow the source's §2.2.4, its invariant-region `Q` convention from §2.2.2, and condition
(5), used in §3.3. These give a neighborhood of synchrony in the nonnegative orthant.

Source: B. Fernandez and M. Tanzi, "Feedback-delay dependence of the stability of cluster
periodic orbits in populations of degrade-and-fire oscillators with common activator",
Journal of Mathematical Biology 90 (2025), 27, Proposition 3.1 and §3.1–§3.3,
https://doi.org/10.1007/s00285-024-02169-7; preprint arXiv:2405.07752,
https://doi.org/10.48550/arXiv.2405.07752. The source's footnote 4 comments on robustness
to small additive reset noise in numerical experiments; it supplies no stochastic model
or quantified stochastic theorem beyond this deterministic proposition. -/
public theorem_wanted delay_dependent_stability_of_synchrony
    (R β ν : ℝ) (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) :
    (∀ τ ∈ Set.Ico (0 : ℝ) R, Rtau R β ν τ > 0 ∧ nutau β ν τ < β →
      ∃ AFP, IsF1FixedPoint R β ν τ AFP) ∧
    (ν < β / (1 + β * R) →
      (∃ AFP : ℝ, IsF1FixedPoint R β ν 0 AFP ∧
        ∀ n : ℕ,
          syncFP n AFP ∈ sectionSet R β ν 0 n ∧
          Function.IsFixedPt (returnMap R β ν 0 n) (syncFP n AFP) ∧
          ¬ IsLyapunovStable (returnMap R β ν 0 n) (syncFP n AFP)
            (sectionSet R β ν 0 n)) ∧
      ∃ τ0 : ℝ, 0 < τ0 ∧ τ0 ≤ R ∧
        ∀ τ' ∈ Set.Ioo (0 : ℝ) τ0,
          (Rtau R β ν τ' > 0 ∧ nutau β ν τ' < β) ∧
          ∃ AFP' : ℝ, IsF1FixedPoint R β ν τ' AFP' ∧
            ∀ n : ℕ,
              syncFP n AFP' ∈ sectionSet R β ν τ' n ∧
              Function.IsFixedPt (returnMap R β ν τ' n) (syncFP n AFP') ∧
              IsLocallyAsymptoticallyStable (returnMap R β ν τ' n) (syncFP n AFP')
                (sectionSet R β ν τ' n))

end WantedExt.Biology.DegradeAndFireSynchronyWanted
