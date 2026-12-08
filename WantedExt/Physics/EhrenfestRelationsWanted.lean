/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhyslibExt.Quantum.FiniteState

/-! # Ehrenfest relations for a particle on the line -/

namespace WantedExt.Physics

open MeasureTheory Quantum.FiniteState

/-- **Ehrenfest relations for a particle on the line, as a statement.**
For positive mass `m` and Planck constant `ℏ`, a Schwartz-valued solution of the
Schrödinger equation for a real smooth potential whose every derivative is polynomially bounded
has real, differentiable unnormalized norm, position and momentum integrals. Their derivatives
are respectively zero, momentum divided by mass, and the integral of the force `-V'` against
the squared modulus of the wavefunction.

`Differentiable ℝ ψ` uses the Fréchet topology of `SchwartzMap ℝ ℂ` itself, and
`Function.HasTemperateGrowth V` includes smoothness and polynomial bounds for every derivative.
The position integral agrees with the expectation of `positionOperator`; physical momentum
uses `ℏ` times `momentumOperator`, with its differentiability domain supplied by Schwartz
regularity. The momentum integral has zero imaginary part, so its real part loses no information.
No normalization or nonzero-state hypothesis is imposed.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, California Institute of Technology, §20-7 with §7-4,
https://www.feynmanlectures.caltech.edu/III_20.html#Ch20-S7. -/
public theorem_wanted ehrenfest_relations
    (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x) :
    let N : ℝ → ℝ := fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2
    let X : ℝ → ℝ := fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2
    let P : ℝ → ℂ := fun t => ∫ x : ℝ, star (ψ t x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)
    Differentiable ℝ N ∧ Differentiable ℝ X ∧ Differentiable ℝ P ∧
      ∀ t : ℝ,
        (P t).im = 0 ∧
        (∫ x : ℝ, star (ψ t x) * positionOperator.op
          ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) = (X t : ℂ) ∧
        HasDerivAt N 0 t ∧
        HasDerivAt X ((P t).re / m) t ∧
        HasDerivAt P (-((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2) : ℝ) : ℂ) t

end WantedExt.Physics
