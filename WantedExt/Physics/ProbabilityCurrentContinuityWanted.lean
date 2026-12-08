/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-! # Probability current and continuity in an electromagnetic field -/

open scoped BigOperators

namespace WantedExt.Physics

namespace ProbabilityCurrentContinuity

/-- The time partial derivative, with the spatial coordinate fixed. -/
public noncomputable def timePartial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ × (Fin d → ℝ) → E) (p : ℝ × (Fin d → ℝ)) : E :=
  deriv (fun t => f (t, p.2)) p.1

/-- The spatial partial derivative in coordinate `j`, with time fixed. -/
public noncomputable def spatialPartial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ × (Fin d → ℝ) → E) (j : Fin d)
    (p : ℝ × (Fin d → ℝ)) : E :=
  lineDeriv ℝ (fun x => f (p.1, x)) p.2 (Pi.single j 1)

/-- The expansion of the minimally coupled kinetic operator `(-iℏ∇ - qA)²`. -/
public noncomputable def kineticOperator {d : ℕ} (ℏ q : ℝ)
    (A : ℝ × (Fin d → ℝ) → Fin d → ℝ) (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) : ℂ :=
  -((ℏ : ℂ) ^ 2) * (∑ j, spatialPartial (spatialPartial ψ j) j p) +
    Complex.I * ((ℏ * q : ℝ) : ℂ) *
      (∑ j, spatialPartial (fun r => (A r j : ℂ) * ψ r) j p) +
    Complex.I * ((ℏ * q : ℝ) : ℂ) * (∑ j, (A p j : ℂ) * spatialPartial ψ j p) +
    ((q ^ 2 * (∑ j, A p j ^ 2) : ℝ) : ℂ) * ψ p

/-- The probability density `|ψ|²`. -/
public noncomputable def density {d : ℕ} (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) : ℝ :=
  Complex.normSq (ψ p)

/-- The probability current computed from the kinetic momentum `-iℏ∇ - qA`. -/
public noncomputable def current {d : ℕ} (m ℏ q : ℝ)
    (A : ℝ × (Fin d → ℝ) → Fin d → ℝ) (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) (j : Fin d) : ℝ :=
  (starRingEnd ℂ (ψ p) *
    (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p - ((q * A p j : ℝ) : ℂ) * ψ p)).re / m

end ProbabilityCurrentContinuity

open ProbabilityCurrentContinuity

/-- On an open spatial domain in `ℝᵈ` and an open time interval, a solution of the minimally
coupled Schrödinger equation with positive mass and Planck parameter has probability density
`ρ = |ψ|²` and current `J = Re (conj ψ * (-iℏ∇ - qA) ψ) / m`. The current also equals
`(ℏ / m) Im (conj ψ * ∇ψ) - (q / m) A |ψ|²`. Its divergence and the time derivative of the
density exist, are continuous, and sum to zero throughout the domain.

Space is represented by its Cartesian coordinates `Fin d → ℝ`. The fields are ambient
functions whose regularity and equation are required only on `I × U`; values outside this
open domain do not affect the statement. Spatial partials use coordinate line derivatives.
The hypotheses require exactly the time derivative, first spatial derivatives, and all second
spatial derivatives of `ψ`, with continuity on the domain, and first spatial derivatives of
the real vector potential. No second time or mixed time-space derivatives are required.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, California Institute of Technology online edition,
Sections 21-1, 21-2 and 21-3. -/
public theorem_wanted probability_current_continuity (d : ℕ) (hd : 1 ≤ d)
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (A : ℝ × (Fin d → ℝ) → Fin d → ℝ)
    (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (hφ : ContinuousOn φ (I ×ˢ U)) (hA : ContinuousOn A (I ×ˢ U))
    (hASpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A (p.1, x)) (spatialPartial A j p) p.2 (Pi.single j 1))
    (hASpaceCont : ∀ j, ContinuousOn (spatialPartial A j) (I ×ˢ U))
    (hψTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => ψ (t, p.2)) (timePartial ψ p) p.1)
    (hψTimeCont : ContinuousOn (timePartial ψ) (I ×ˢ U))
    (hψSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => ψ (p.1, x)) (spatialPartial ψ j p) p.2 (Pi.single j 1))
    (hψSpaceCont : ∀ j, ContinuousOn (spatialPartial ψ j) (I ×ˢ U))
    (hψSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial ψ k (p.1, x))
        (spatialPartial (spatialPartial ψ k) j p) p.2 (Pi.single j 1))
    (hψSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial ψ k) j) (I ×ˢ U))
    (hSchrodinger : ∀ p ∈ I ×ˢ U,
      Complex.I * (ℏ : ℂ) * timePartial ψ p =
        kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) :
    let ρ := density ψ
    let J := current m ℏ q A ψ
    let divJ := fun p => ∑ j, spatialPartial (fun r => J r j) j p
    (∀ p ∈ I ×ˢ U, ∀ j,
      J p j = ℏ / m * (starRingEnd ℂ (ψ p) * spatialPartial ψ j p).im -
        q / m * A p j * ρ p) ∧
    (∀ p ∈ I ×ˢ U, HasDerivAt (fun t => ρ (t, p.2)) (timePartial ρ p) p.1) ∧
    ContinuousOn (timePartial ρ) (I ×ˢ U) ∧
    (∀ p ∈ I ×ˢ U, ∀ j,
      HasLineDerivAt ℝ (fun x => J (p.1, x) j)
        (spatialPartial (fun r => J r j) j p) p.2 (Pi.single j 1)) ∧
    ContinuousOn divJ (I ×ˢ U) ∧
    ∀ p ∈ I ×ˢ U, timePartial ρ p + divJ p = 0

end WantedExt.Physics
