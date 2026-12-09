/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.QuantumMechanics.ProbabilityCurrentContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation

namespace WantedExt.Physics

open ProbabilityCurrentContinuity

/-- **Gauge covariance of the Schrödinger equation.**
Let `d : ℕ`, `I` be an open time interval, `U ⊆ ℝᵈ` open, `m, ℏ > 0`, and `q ∈ ℝ`. The real
potentials `φ, A` are continuous with continuous first spatial partials of `A`. The fields
`ψ : ℝ × ℝᵈ → ℂ` and `χ : ℝ × ℝᵈ → ℝ` have continuous first time, first spatial and
second spatial partials on `I × U`; existence of these derivatives is required explicitly.
All derivatives are at fixed time or fixed position, using ambient extensions of the fields.
For `g = exp (i q χ / ℏ)`, `A' = A + ∇χ`, `φ' = φ - ∂ₜχ`, `ψ' = g ψ`, `D = -iℏ∇ - qA` and
`D' = -iℏ∇ - qA'`, on `I × U`: the kinetic momentum is covariant, `D'ψ' = g Dψ`; `ψ` solves
the Schrödinger equation `iℏ ∂ₜψ = (2m)⁻¹ D·Dψ + qφψ`, with
`D·Dψ = -ℏ²Δψ + iℏq ∇·(Aψ) + iℏq A·∇ψ + q²|A|²ψ`, if and only if `ψ'` solves it with `A'`
and `φ'`; and the density `|ψ|²` and the current `m⁻¹ Re(ψ̄ Dψ)` are unchanged. The
transformed potentials retain the stated regularity. When
`d = 3`, they have the same magnetic field `∇ × A`, with three-dimensional coordinate
indices transported to `Fin d`. If `φ` also has continuous first spatial partials, `A` has
a continuous time derivative, and `χ` is jointly `C²` on `I × U`, the electric field
`-∇φ - ∂ₜA` is unchanged in every dimension.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, online edition, California Institute of Technology,
Sections 21-1 to 21-3, https://www.feynmanlectures.caltech.edu/III_21.html, for the
Schrödinger equation of a charged particle in the potentials `φ, A` (Eq. (21.3)), the
probability density and current (Eqs. (21.7), (21.12)) and the two kinds of momentum,
`-iℏ∇` and `-iℏ∇ - qA` (Eqs. (21.13)–(21.15)). The source does not state the gauge
transformation or the conclusions above. -/
public theorem_wanted gauge_covariance_schrodinger {d : ℕ}
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (A : ℝ × (Fin d → ℝ) → Fin d → ℝ)
    (ψ : ℝ × (Fin d → ℝ) → ℂ) (χ : ℝ × (Fin d → ℝ) → ℝ)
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
    (hχTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => χ (t, p.2)) (timePartial χ p) p.1)
    (hχTimeCont : ContinuousOn (timePartial χ) (I ×ˢ U))
    (hχSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => χ (p.1, x)) (spatialPartial χ j p) p.2 (Pi.single j 1))
    (hχSpaceCont : ∀ j, ContinuousOn (spatialPartial χ j) (I ×ˢ U))
    (hχSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial χ k (p.1, x))
        (spatialPartial (spatialPartial χ k) j p) p.2 (Pi.single j 1))
    (hχSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial χ k) j) (I ×ˢ U)) :
    let g : ℝ × (Fin d → ℝ) → ℂ :=
      fun p => Complex.exp (Complex.I * ((q * χ p / ℏ : ℝ) : ℂ))
    let A' : ℝ × (Fin d → ℝ) → Fin d → ℝ :=
      fun p j => A p j + spatialPartial χ j p
    let φ' : ℝ × (Fin d → ℝ) → ℝ := fun p => φ p - timePartial χ p
    let ψ' : ℝ × (Fin d → ℝ) → ℂ := fun p => g p * ψ p
    let curl : (d = 3) → (ℝ × (Fin d → ℝ) → Fin d → ℝ) →
        ℝ × (Fin d → ℝ) → Fin 3 → ℝ :=
      fun hd V p =>
        let e : Fin 3 → Fin d := Fin.cast hd.symm
        ![spatialPartial (fun r => V r (e 2)) (e 1) p -
            spatialPartial (fun r => V r (e 1)) (e 2) p,
          spatialPartial (fun r => V r (e 0)) (e 2) p -
            spatialPartial (fun r => V r (e 2)) (e 0) p,
          spatialPartial (fun r => V r (e 1)) (e 0) p -
            spatialPartial (fun r => V r (e 0)) (e 1) p]
    (∀ p ∈ I ×ˢ U, ∀ j,
      -Complex.I * (ℏ : ℂ) * spatialPartial ψ' j p - ((q * A' p j : ℝ) : ℂ) * ψ' p =
        g p * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
          ((q * A p j : ℝ) : ℂ) * ψ p)) ∧
    ((∀ p ∈ I ×ˢ U,
      Complex.I * (ℏ : ℂ) * timePartial ψ p =
        kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) ↔
      (∀ p ∈ I ×ˢ U,
        Complex.I * (ℏ : ℂ) * timePartial ψ' p =
          kineticOperator ℏ q A' ψ' p / ((2 * m : ℝ) : ℂ) +
            ((q * φ' p : ℝ) : ℂ) * ψ' p)) ∧
    (∀ p ∈ I ×ˢ U,
      density ψ' p = density ψ p ∧ ∀ j, current m ℏ q A' ψ' p j = current m ℏ q A ψ p j) ∧
    (ContinuousOn φ' (I ×ˢ U) ∧ ContinuousOn A' (I ×ˢ U) ∧
      (∀ j p, p ∈ I ×ˢ U → HasLineDerivAt ℝ (fun x => A' (p.1, x))
        (spatialPartial A' j p) p.2 (Pi.single j 1)) ∧
      (∀ j, ContinuousOn (spatialPartial A' j) (I ×ˢ U))) ∧
    (∀ hd : d = 3, ∀ p ∈ I ×ˢ U, curl hd A' p = curl hd A p) ∧
    (∀ (hφSpace : ∀ j p, p ∈ I ×ˢ U →
        HasLineDerivAt ℝ (fun x => φ (p.1, x)) (spatialPartial φ j p) p.2 (Pi.single j 1))
      (hφSpaceCont : ∀ j, ContinuousOn (spatialPartial φ j) (I ×ˢ U))
      (hATime : ∀ p ∈ I ×ˢ U,
        HasDerivAt (fun t => A (t, p.2)) (timePartial A p) p.1)
      (hATimeCont : ContinuousOn (timePartial A) (I ×ˢ U))
      (hχC2 : ContDiffOn ℝ 2 χ (I ×ˢ U)),
      ∀ p ∈ I ×ˢ U, ∀ j,
        -spatialPartial φ' j p - (timePartial A' p) j =
          -spatialPartial φ j p - (timePartial A p) j)

end WantedExt.Physics
