/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Div
public import MathlibExt.ControlTheory.NyquistArc

namespace ControlTheory.NyquistArc

open Set Polynomial

/-- **The large and small arcs of the Nyquist contour.** For a proper real rational function
`L = n/d` with `d ≠ 0`, coprime `n,d` and `d + n ≠ 0`, the large circles converge uniformly
in angle to a value `ℓ`. All poles and characteristic zeros are strictly inside any
sufficiently large circle. If `1 + ℓ ≠ 0`, the large right semicircle maps under `1 + L`
into the disc of radius `‖1 + ℓ‖ / 2` about `1 + ℓ`, with absolute argument change less than
`π` and tending to zero. At an imaginary-axis pole `c` of order `k > 0`, the sufficiently
small punctured closed right half-disc about `c` contains no other zero or pole of `L` or
`1 + L`. On its upward arc, `L` is `u r⁻ᵏ exp(-ikθ) (1 + e(r, θ))` with `u ≠ 0` and
uniformly vanishing error; its norm diverges uniformly and its continuous argument change
converges to `-kπ`. For large outer radii and small indentation radii, the remaining contour
interior contains exactly the poles and characteristic zeros in the open right half-plane.
See Åström and Murray, *Feedback Systems*, 2nd ed., §10.2, Figure 10.4. -/
theorem_wanted large_and_small_arcs (n d : Polynomial ℝ) (hd : d ≠ 0)
    (hcoprime : IsCoprime n d)
    (hproper : n.natDegree ≤ d.natDegree) (hcharacteristic : d + n ≠ 0) :
    let L := rationalValue n d
    let a := -Real.pi / 2
    let b := Real.pi / 2
    let N := {z : ℂ | aeval z n = 0}
    let P := {z : ℂ | aeval z d = 0}
    let Z := {z : ℂ | aeval z (d + n) = 0}
    let axisPoles := {z ∈ P | z.re = 0}
    (∃ ℓ : ℂ,
      (∀ η > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ : ℝ, dist (L (circleMap 0 R θ)) ℓ < η) ∧
      (∃ R₀ > 0, ∀ R ≥ R₀, ∀ z ∈ P ∪ Z, ‖z‖ < R) ∧
      (1 + ℓ ≠ 0 → ∀ η > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
        (∀ θ ∈ Icc a b, dist (1 + L (circleMap 0 R θ)) (1 + ℓ) < ‖1 + ℓ‖ / 2) ∧
          ∃ Δ : ℝ, IsArgumentChange (fun θ => 1 + L (circleMap 0 R θ)) a b Δ ∧
            |Δ| < Real.pi ∧ |Δ| < η)) ∧
    (∀ c ∈ axisPoles, ∀ k : ℕ,
      k = (d.map (algebraMap ℝ ℂ)).rootMultiplicity c → 0 < k →
      ∃ u : ℂ, u ≠ 0 ∧ ∃ e : ℝ → ℝ → ℂ, ∃ change : ℝ → ℝ, ∃ r₀ > 0,
        (∀ r : ℝ, 0 < r → r < r₀ →
          IsArgumentChange (fun θ => L (circleMap c r θ)) a b (change r) ∧
            ∀ θ ∈ Icc a b,
              circleMap c r θ ∉ N ∪ P ∪ Z ∧
              L (circleMap c r θ) = u * ((r : ℂ) ^ k)⁻¹ *
                  Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) * (1 + e r θ)) ∧
        (∀ η > 0, ∃ r₁ > 0, ∀ r : ℝ, 0 < r → r < r₁ →
          (∀ θ ∈ Icc a b, ‖e r θ‖ < η) ∧ |change r + (k : ℝ) * Real.pi| < η) ∧
        (∀ K > 0, ∃ r₁ > 0, ∀ r : ℝ, 0 < r → r < r₁ →
          ∀ θ ∈ Icc a b, K < ‖L (circleMap c r θ)‖)) ∧
    (∃ R₀ > 0, ∃ r₀ > 0, ∀ R ≥ R₀, ∀ r : ℝ, 0 < r → r < r₀ →
      P ∩ indentedInterior axisPoles R r = {z ∈ P | 0 < z.re} ∧
      Z ∩ indentedInterior axisPoles R r = {z ∈ Z | 0 < z.re})

end ControlTheory.NyquistArc
