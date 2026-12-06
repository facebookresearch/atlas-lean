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

/-- For `n ≥ 1`, the barycentric weights of the `n + 1` Chebyshev points on `[-1, 1]`
are proportional to alternating sines for the first kind and alternating signs with half
weight at the endpoints for the second kind. The positive common factors cancel in
Mathlib's second barycentric formula, `Lagrange.eval_interpolate_not_at_node'`.
The magnitudes vary by factors at most `n + 1` and `2`, respectively, giving the stated
`O(n)` bound. The increasing affine map to `[a, b]`, with `a < b`, multiplies the canonical
weights by `2^n / (b - a)^n`.

Source: J.-P. Berrut and L. N. Trefethen, [*Barycentric Lagrange interpolation*](https://people.maths.ox.ac.uk/trefethen/barycentric.pdf),
SIAM Review 46(3):501–517 (2004), §5, equations (5.2)–(5.4) and the interval-scaling remark. -/
public theorem_wanted chebyshev_barycentric_weights (n : ℕ) (hn : 1 ≤ n) :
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
