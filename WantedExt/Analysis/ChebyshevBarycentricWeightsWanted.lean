/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.LinearAlgebra.Lagrange

/-! # Barycentric weights for Chebyshev points -/

namespace WantedExt.Analysis.ChebyshevBarycentricWeightsWanted

/-- For `n + 1` Chebyshev points, the first-kind weights are proportional to the alternating
sines of the node angles, and the second-kind weights are proportional to alternating signs
with half weight at the two endpoints. Each proportionality uses a single positive factor.
Within the two families, the ratio of the magnitudes of any two weights is at most `n + 1`
and `2`, respectively. The increasing affine map from `[-1, 1]` to `[a, b]` multiplies the
unnormalized weights by `2^n / (b - a)^n`.

See Berrut and Trefethen, [*Barycentric Lagrange Interpolation*](https://people.maths.ox.ac.uk/trefethen/barycentric.pdf),
§5, equations (5.2)–(5.4) and the interval-scaling remark (p. 506). This declaration uses
Mathlib's `Lagrange.nodalWeight` and `Polynomial.Chebyshev.node`. The second-kind nodal
derivative magnitudes also appear as private lemmas in `ChebyshevLebesgue`. -/
public theorem_wanted chebyshev_barycentric_weights (n : ℕ) (_hn : 1 ≤ n) :
    let s := Finset.range (n + 1)
    let θ := fun j : ℕ => (2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 2)
    let x₁ := fun j : ℕ => Real.cos (θ j)
    let x₂ := Polynomial.Chebyshev.node n
    let δ := fun j : ℕ => if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ j ∈ s, Lagrange.nodalWeight s x₁ j = c₁ * ((-1 : ℝ) ^ j * Real.sin (θ j))) ∧
      (∀ j ∈ s, Lagrange.nodalWeight s x₂ j = c₂ * ((-1 : ℝ) ^ j * δ j))) ∧
    (∀ i ∈ s, ∀ j ∈ s,
      |Lagrange.nodalWeight s x₁ i| ≤ ((n : ℝ) + 1) * |Lagrange.nodalWeight s x₁ j| ∧
      |Lagrange.nodalWeight s x₂ i| ≤ 2 * |Lagrange.nodalWeight s x₂ j|) ∧
    (∀ a b : ℝ, a < b →
      let move := fun x : ℝ => a + (b - a) * (x + 1) / 2
      let scale := (2 : ℝ) ^ n / (b - a) ^ n
      ∀ j ∈ s,
        Lagrange.nodalWeight s (move ∘ x₁) j = scale * Lagrange.nodalWeight s x₁ j ∧
        Lagrange.nodalWeight s (move ∘ x₂) j = scale * Lagrange.nodalWeight s x₂ j)

end WantedExt.Analysis.ChebyshevBarycentricWeightsWanted
