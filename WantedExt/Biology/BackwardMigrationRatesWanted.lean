/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

namespace WantedExt.Biology.BackwardMigrationRatesWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards (Channel backwardRate eventRate)

/-- Forward migrants per unit time; `m` is an emigration fraction. -/
def forwardFlow {K : Type*} (ν : K → ℝ → ℝ) (m : K → K → ℝ → ℝ)
    (k j : K) (t : ℝ) : ℝ := m k j t * ν k t

/-- For a rate `h` and start `τ`, the waiting-time density `h (τ + w) * exp (-∫ s in τ..τ + w, h s)`. -/
noncomputable def waitingDensity (h : ℝ → ℝ) (τ w : ℝ) : ℝ :=
  h (τ + w) * Real.exp (-(∫ s in τ..τ + w, h s))

/-- For `u ∈ (0, 1)`, the least `w ≥ 0` with `-log (1 - u) ≤ ∫ s in τ..τ + w, h s`, and `∞` if
there is none; `∞` for `u ∈ {0, 1}`. -/
noncomputable def inverseWaiting (h : ℝ → ℝ) (τ : ℝ) (u : unitInterval) : ℝ≥0∞ :=
  if 0 < (u : ℝ) ∧ (u : ℝ) < 1 then
    sInf {v | ∃ w : ℝ, 0 ≤ w ∧ v = ENNReal.ofReal w ∧
      -Real.log (1 - (u : ℝ)) ≤ ∫ s in τ..τ + w, h s}
  else ∞

/-- The waiting time from `τ` to the first point of `η` at or after `τ` (the least `t - τ` with
`η [τ, t] ≠ 0`); `∞` if there is none. -/
noncomputable def firstWaiting (τ : ℝ) (η : Measure ℝ) : ℝ≥0∞ :=
  sInf {v | ∃ t : ℝ, τ ≤ t ∧ v = ENNReal.ofReal (t - τ) ∧ η (Icc τ t) ≠ 0}

/-- The subprobability law of finite waiting times, represented on the real line. -/
noncomputable def finiteWaitingLaw (μ : Measure ℝ≥0∞) : Measure ℝ :=
  (μ.restrict {w | w ≠ ∞}).map ENNReal.toReal

/-- The finite-window Poisson law with intensity `h(t) dt`. -/
noncomputable def windowLaw (h : ℝ → ℝ) (τ T : ℝ)
    (hi : IntegrableOn h (Icc τ T)) : Measure (Measure ℝ) := by
  letI := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  exact MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
    ((volume.restrict (Icc τ T)).withDensity (fun t => ENNReal.ofReal (h t)))

/-- Independent continuous uniforms, one for each competing event. -/
noncomputable def noiseLaw (K : Type*) [Fintype K] [DecidableEq K] :
    Measure (Channel K → unitInterval) := Measure.pi fun _ => volume

/-- The smallest waiting time; if every clock is infinite it is infinite too. -/
noncomputable def nextWaiting {K : Type*} (w : Channel K → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ e, w e

/-- Choose a finite earliest event, with arbitrary tie breaking; `none` means no event. -/
noncomputable def nextEvent {K : Type*} (w : Channel K → ℝ≥0∞) : Option (Channel K) := by
  classical
  exact if he : ∃ e, w e = nextWaiting w ∧ w e < ∞ then some he.choose else none

/-- `(a₁ + b₁ t)(a₂ + b₂ t) / (a₃ + b₃ t)`, the backward rate when the emigration fraction, the
source size and the receiving size are affine (Eq. (5)). -/
noncomputable def linearMigrationRate (a₁ b₁ a₂ b₂ a₃ b₃ t : ℝ) : ℝ :=
  (a₁ + b₁ * t) * (a₂ + b₂ * t) / (a₃ + b₃ * t)

/-- `(b₁ b₂ / a₃) X² + ((a₁ b₂ + b₁ a₂) / a₃) X + a₁ a₂ / a₃`, the expansion of
`(a₁ + b₁ X)(a₂ + b₂ X) / a₃`. -/
noncomputable def constantSizePolynomial (a₁ b₁ a₂ b₂ a₃ : ℝ) : Polynomial ℝ :=
  Polynomial.C (b₁ * b₂ / a₃) * Polynomial.X ^ 2 +
    Polynomial.C ((a₁ * b₂ + b₁ * a₂) / a₃) * Polynomial.X +
    Polynomial.C (a₁ * a₂ / a₃)

/-- Allocate the forward flow into the union in proportion to a daughter's size. -/
noncomputable def daughterFlow (νA mAB νD νB : ℝ) : ℝ := mAB * νA * (νD / νB)

/-- Backward migration with prescribed time-dependent effective sizes, in the units where
two lineages coalesce at rate `1 / ν`. The returned family supplies independent non-homogeneous
Poisson clocks for every fixed lineage configuration and starting time. Its finite-window laws
use the finite-intensity Poisson construction, and its first-event laws agree with independent
continuous-uniform hazard inversion. For `l = fun _ => 2`, a coalescence clock has density
`(1 / ν k t) * exp (-∫ x in 0..t, 1 / ν k x)` at `τ = 0`. For `l = fun _ => 1`, a migration
clock has rate `m j k t * ν j t / ν k t` and that rate times its integrated-hazard survival.
The next event minimizes the waiting times. Affine inputs give the rational rate, its affine
plus reciprocal decomposition, or a polynomial of degree at most two for a constant denominator,
with the displayed closed-form integrals. Splitting a population preserves the aggregate flow
and allocates immigrants proportionally to daughter sizes.

Measurability and local integrability of the nonnegative rates make the finite-window intensities
finite and the cumulative hazards continuous. No finite total hazard or strictly increasing
hazard is assumed: finite-time densities may be defective, `∞` records no event, and inversion
selects the earliest solution. The process laws are required only for `τ ≥ 0`.

Source: J. Heled, D. Bryant and A. J. Drummond, "Simulating gene trees under the multispecies
coalescent and time-dependent migration", BMC Evolutionary Biology 13 (2013), 44, Methods,
Equations 1–5 and the multispecies extension, https://doi.org/10.1186/1471-2148-13-44. -/
def_wanted backwardMigrationRates (K : Type*) [Fintype K] [DecidableEq K]
    (ν : K → ℝ → ℝ) (m : K → K → ℝ → ℝ)
    (hν : ∀ k t, 0 ≤ t → 0 < ν k t)
    (hm : ∀ k j t, 0 ≤ t → 0 ≤ m k j t)
    (hνmeas : ∀ k, Measurable (ν k))
    (hmmeas : ∀ k j, Measurable (m k j))
    (hloc : ∀ (l : K → ℕ) (e : Channel K) (τ T : ℝ), 0 ≤ τ → τ ≤ T →
      IntegrableOn (eventRate ν m l e) (Icc τ T)) :
    {P : (K → ℕ) → ℝ → Measure (Channel K → Measure ℝ) //
      (∀ (l : K → ℕ) (τ : ℝ) (hτ : 0 ≤ τ),
        IsProbabilityMeasure (P l τ) ∧
        iIndepFun (fun e η => η e) (P l τ) ∧
        (∀ T (hT : τ ≤ T),
          (P l τ).map (fun η e => (η e).restrict (Icc τ T)) =
            Measure.pi (fun e => windowLaw (eventRate ν m l e) τ T (hloc l e τ T hτ hT))) ∧
        (∀ᵐ η ∂P l τ, ∀ e, η e (Iio τ) = 0) ∧
        (P l τ).map (fun η e => firstWaiting τ (η e)) =
          (noiseLaw K).map (fun u e => inverseWaiting (eventRate ν m l e) τ (u e)) ∧
        (∀ e,
          let h := eventRate ν m l e
          let μ := (P l τ).map (fun η => firstWaiting τ (η e))
          finiteWaitingLaw μ = volume.withDensity (fun w =>
            if 0 ≤ w then ENNReal.ofReal (waitingDensity h τ w) else 0) ∧
          (∀ w : ℝ, 0 ≤ w →
            μ {v | ENNReal.ofReal w < v} = ENNReal.ofReal (Real.exp (-(∫ s in τ..τ + w, h s)))) ∧
          (∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 →
            (∀ w : ℝ, 0 ≤ w → inverseWaiting h τ u = ENNReal.ofReal w →
              (∫ s in τ..τ + w, h s) = -Real.log (1 - (u : ℝ))) ∧
            (inverseWaiting h τ u = ∞ ↔
              ¬∃ w : ℝ, 0 ≤ w ∧ -Real.log (1 - (u : ℝ)) ≤ ∫ s in τ..τ + w, h s))) ∧
        (∀ u : Channel K → unitInterval,
          let w := fun e => inverseWaiting (eventRate ν m l e) τ (u e)
          match nextEvent w with
          | none => ∀ e, w e = ∞
          | some e => w e = nextWaiting w ∧ w e < ∞ ∧ ∀ j, w e ≤ w j)) ∧
      iIndepFun (fun e u => (u e : ℝ)) (noiseLaw K) ∧
      (∀ e : Channel K, HasLaw (fun u => (u e : ℝ))
        (volume.restrict (Ioo (0 : ℝ) 1)) (noiseLaw K)) ∧
      (∀ (k j : K) (a₁ b₁ a₂ b₂ a₃ b₃ L R : ℝ),
        (∀ t ∈ Icc L R, m j k t = a₁ + b₁ * t ∧
          ν j t = a₂ + b₂ * t ∧ ν k t = a₃ + b₃ * t) →
        ∀ t ∈ Icc L R, backwardRate ν m k j t = linearMigrationRate a₁ b₁ a₂ b₂ a₃ b₃ t) ∧
      (∀ (a₁ b₁ a₂ b₂ a₃ b₃ L R : ℝ), L < R →
        (∀ t ∈ Icc L R, 0 < a₃ + b₃ * t) →
        let f := linearMigrationRate a₁ b₁ a₂ b₂ a₃ b₃
        (b₃ ≠ 0 → ∃ c₀ c₁ c₂ : ℝ,
          (∀ t ∈ Icc L R, f t = c₀ + c₁ * t + c₂ / (a₃ + b₃ * t)) ∧
          (∀ s ∈ Icc L R, ∀ t ∈ Icc L R,
            (∫ x in s..t, f x) = c₀ * (t - s) + c₁ / 2 * (t ^ 2 - s ^ 2) +
              c₂ / b₃ * Real.log ((a₃ + b₃ * t) / (a₃ + b₃ * s)))) ∧
        (b₃ = 0 →
          let q := constantSizePolynomial a₁ b₁ a₂ b₂ a₃
          (∀ t ∈ Icc L R, f t = q.eval t) ∧ q.natDegree ≤ 2 ∧
          (b₁ * b₂ ≠ 0 → q.natDegree = 2) ∧
          (∀ s ∈ Icc L R, ∀ t ∈ Icc L R,
            (∫ x in s..t, f x) = a₁ * a₂ / a₃ * (t - s) +
              (a₁ * b₂ + b₁ * a₂) / (2 * a₃) * (t ^ 2 - s ^ 2) +
              b₁ * b₂ / (3 * a₃) * (t ^ 3 - s ^ 3)))) ∧
      (∀ νA νB₁ νB₂ mAB mBA : ℝ, 0 < νA → 0 < νB₁ → 0 < νB₂ →
        0 ≤ mAB → 0 ≤ mBA →
        let νB := νB₁ + νB₂
        let F₁ := daughterFlow νA mAB νB₁ νB
        let F₂ := daughterFlow νA mAB νB₂ νB
        F₁ + F₂ = mAB * νA ∧
        F₁ / νB₁ = mAB * νA / νB ∧ F₂ / νB₂ = mAB * νA / νB ∧
        mBA * νB₁ / νA + mBA * νB₂ / νA = mBA * νB / νA)}

end WantedExt.Biology.BackwardMigrationRatesWanted
