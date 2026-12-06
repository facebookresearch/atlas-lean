/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.XorConstruction
public import MathlibExt.Probability.TotalVariationDistance

public section

namespace MathlibExt.Probability.XorLemmaWanted

open MathlibExt.Probability.XorConstruction
open MathlibExt.Probability.TotalVariationDistance

open scoped BigOperators

/-- **XOR lemma for statistical distance.** For probability mass functions `p₀` and `p₁` on a
finite type with measurable singletons, the statistical distance between their XOR laws of
opposite parity at arity `n + 1` equals the input statistical distance raised to `n + 1`.
For every tuple `x`, the real mass of the parity-false law minus that of the parity-true law
is `(2 : ℝ)⁻¹ ^ n` times the product of the coordinatewise real mass differences
`p₀(xᵢ) - p₁(xᵢ)`. Writing the positive arity as `n + 1` covers every `k ≥ 1`. The output
carries the product σ-algebra, and statistical distance is the supremum of absolute
differences of event probabilities, with values in `[0, 1]`.

Source: A. Sahai and S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*,
Journal of the ACM 50(2) (2003), 196–249, Lemma 3.5, p. 210,
https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf. -/
theorem_wanted totalVariationDist_xorLaw {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p₀ p₁ : PMF α) (n : ℕ) :
    totalVariationDist (xorLaw p₀ p₁ n false).toMeasure (xorLaw p₀ p₁ n true).toMeasure =
      totalVariationDist p₀.toMeasure p₁.toMeasure ^ (n + 1) ∧
      ∀ x : Fin (n + 1) → α,
        (xorLaw p₀ p₁ n false x).toReal - (xorLaw p₀ p₁ n true x).toReal =
          (2 : ℝ)⁻¹ ^ n * ∏ i, ((p₀ (x i)).toReal - (p₁ (x i)).toReal)

end MathlibExt.Probability.XorLemmaWanted
