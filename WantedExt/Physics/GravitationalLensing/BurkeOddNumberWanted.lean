/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # Burke's odd-number theorem -/

open Set MeasureTheory Matrix
open scoped ContDiff

namespace WantedExt.Physics.GravitationalLensing

/-- **Burke's odd-number theorem.** Thin-lens approximation, dimensionless angles in `ℝ²`. Let
the convergence `κ : ℝ² → [0, ∞)` be smooth, bounded and integrable, and let the lens potential
`ψ` be smooth with `∇²ψ = 2κ` (`glConvergence ψ = κ`) and deflection
`α(θ) = ∇ψ(θ) = (1/π) ∫ κ(θ') (θ - θ') / |θ - θ'|² d²θ'` (`glDeflection`). Let
`η(θ) = θ - ∇ψ(θ)` be the lens map (`glLensMap`) with Jacobian `A = I - Hess ψ`
(`glLensJacobian`); the images of a source `β` are the solutions of `η(θ) = β` (`glImages`),
the critical points of the Fermat potential. If `β` is not on a caustic (`det A ≠ 0` at every
image), then the number `n` of images is finite and, with `n_min`, `n_sad`, `n_max` the numbers of
images with `det A > 0, tr A > 0` (minima), `det A < 0` (saddles) and `det A > 0, tr A < 0`
(maxima), `n_min - n_sad + n_max = 1` and `n = 1 + 2 n_sad`; in particular `n` is odd.

Sources: W. L. Burke, "Multiple gravitational imaging by distributed masses", Astrophys. J. 244
(1981), L1, doi:10.1086/183466; R. H. McKenzie, "A gravitational lens produces an odd number of
images", J. Math. Phys. 26 (1985), 1592–1596, doi:10.1063/1.526923; P. Schneider, J. Ehlers,
E. E. Falco, *Gravitational Lenses* (Springer, 1992). -/
public theorem_wanted burke_oddNumber (κ ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hκsmooth : ContDiff ℝ ∞ κ) (hκnonneg : ∀ θ, 0 ≤ κ θ)
    (hκbdd : ∃ K : ℝ, ∀ θ, κ θ ≤ K) (hκint : Integrable κ)
    (hψ : ContDiff ℝ ∞ ψ) (hpoisson : ∀ θ, glConvergence ψ θ = κ θ)
    (hdefl : ∀ θ, gradient ψ θ = glDeflection κ θ)
    (β : EuclideanSpace ℝ (Fin 2))
    (hcaustic : ∀ θ ∈ glImages ψ β, (glLensJacobian ψ θ).det ≠ 0) :
    let nMin := {θ ∈ glImages ψ β |
      0 < (glLensJacobian ψ θ).det ∧ 0 < (glLensJacobian ψ θ).trace}.ncard
    let nSad := {θ ∈ glImages ψ β | (glLensJacobian ψ θ).det < 0}.ncard
    let nMax := {θ ∈ glImages ψ β |
      0 < (glLensJacobian ψ θ).det ∧ (glLensJacobian ψ θ).trace < 0}.ncard
    (glImages ψ β).Finite ∧
    (nMin : ℤ) - nSad + nMax = 1 ∧
    (glImages ψ β).ncard = 1 + 2 * nSad ∧
    Odd (glImages ψ β).ncard

end WantedExt.Physics.GravitationalLensing
