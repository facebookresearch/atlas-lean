/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import WantedExt.Probability.LogarithmicPotentialWanted

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Probability.LogarithmicPotential

/-- **The logarithmic potential recovers its measure.** For a planar probability measure `μ`
with finite logarithmic moment `∫ log (1 + |w|) dμ(w) < ∞`, its logarithmic potential satisfies
`Δ Uμ = -2π μ`, equivalently `μ = -(1 / (2π)) Δ Uμ`, in the sense of distributions on `ℂ`.
For every smooth compactly supported real test function `φ`, this means
`∫ Uμ(z) Δφ(z) dz = -(2π) ∫ φ(w) dμ(w)`, or equivalently
`∫ φ(w) dμ(w) = -(1 / (2π)) ∫ Uμ(z) Δφ(z) dz`.

The extended-valued potential is finite planar-Lebesgue-almost everywhere, and its real
representative `z ↦ (logarithmicPotential μ z).toReal` is locally integrable. The displayed
integrals use this representative; `EReal.toReal` assigns zero to infinite values, which occur
only on a Lebesgue-null set. Two such probability measures with equal extended-valued
logarithmic potentials planar-Lebesgue-almost everywhere are equal.

Source: C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89,
§4.1, Equation (4.5) and Lemma 4.1, https://doi.org/10.1214/11-PS183. -/
public theorem_wanted logarithmicPotential_recovers_measure (μ : Measure ℂ)
    [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) :
    (∀ᵐ z ∂(volume : Measure ℂ),
      logarithmicPotential μ z ≠ ⊥ ∧ logarithmicPotential μ z ≠ ⊤) ∧
    LocallyIntegrable (fun z => (logarithmicPotential μ z).toReal) (volume : Measure ℂ) ∧
    (∀ φ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ z, (logarithmicPotential μ z).toReal *
        Laplacian.laplacian (φ : ℂ → ℝ) z ∂(volume : Measure ℂ)) =
          -(2 * Real.pi) * ∫ w, φ w ∂μ ∧
      (∫ w, φ w ∂μ) = -(1 / (2 * Real.pi)) *
        ∫ z, (logarithmicPotential μ z).toReal *
          Laplacian.laplacian (φ : ℂ → ℝ) z ∂(volume : Measure ℂ)) ∧
    (∀ (ν : Measure ℂ), IsProbabilityMeasure ν →
      (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂ν) < ⊤ →
      (∀ᵐ z ∂(volume : Measure ℂ), logarithmicPotential μ z = logarithmicPotential ν z) →
      μ = ν)

end WantedExt.Probability.LogarithmicPotential
