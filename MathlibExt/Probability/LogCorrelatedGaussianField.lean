/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
# Log-correlated Gaussian fields

A log-correlated Gaussian field on an open set `D ⊆ ℝ^d` is a centred Gaussian random
distribution whose covariance kernel is `K(x, y) = log (1 / |x - y|) + g(x, y)` with `g`
continuous. Such a field has no pointwise values, so it is a stochastic process indexed by the
smooth compactly supported test functions on `D`, as in the source: the field `h` is linear in
the test function almost surely, all its finite-dimensional distributions are centred Gaussian,
and the covariance of `h f₁` and `h f₂` is `∫∫ K(x, y) f₁(x) f₂(y) dx dy`.

## References

* [N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*
  (§3.2, (3.1)–(3.3))][berestycki2024gff]
* [R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*
  (§2.3, (2.12))][rhodes2013gmc]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Distributions

namespace MathlibExt.Probability

/-- **Log-correlated Gaussian field.** Let `D` be an open subset of `ℝ^d`, `P` a measure on a
sample space and `h` a family of real random variables indexed by the smooth compactly
supported test functions on `D`. Then `h` is a log-correlated Gaussian field if there is a
function `g` on `ℝ^d × ℝ^d`, continuous on `D × D`, such that:

1. `h` is linear almost surely: `h (a f₁ + b f₂) = a h f₁ + b h f₂` almost surely;
2. `h` is a Gaussian process: all its finite-dimensional distributions are Gaussian;
3. `h` is centred: every `h f` is integrable with mean `0`;
4. its covariance kernel is `K(x, y) = log (1 / |x - y|) + g(x, y)`: for all test functions,
   `E[h f₁ · h f₂]` is the iterated Lebesgue integral
   `∫ (∫ (log (1 / |x - y|) + g(x, y)) f₁(x) f₂(y) dy) dx`.

Continuity of `g` on `D × D` makes it bounded on compact subsets of `D × D`. On the diagonal
`x = y`, a null set, the integrand uses Lean's conventions `0⁻¹ = 0` and `log 0 = 0`. The
sources take `D` to be a bounded domain; the definition does not need that.

Source: [N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*
(§3.2, (3.1)–(3.3), pp. 77–78)][berestycki2024gff], which write the covariance as the double
integral `K(f₁, f₂)` (3.2), index the field by a Hilbert space completing the test functions,
and require `g` continuous on the closure of `D`.

Source: [R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*
(§2.3, (2.12), p. 13)][rhodes2013gmc] write the kernel as `ln₊ (T / |x - y|) + g(x, y)` with
`g` continuous and bounded on `D × D`. The definition with `g` continuous on `D × D` only is
the planned page's. -/
def IsLogCorrelatedGaussianField {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Opens (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (h : 𝓓(D, ℝ) → Ω → ℝ) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
    ContinuousOn (Function.uncurry g) ((D : Set (EuclideanSpace ℝ (Fin d))) ×ˢ D) ∧
    (∀ (a b : ℝ) (f₁ f₂ : 𝓓(D, ℝ)),
      h (a • f₁ + b • f₂) =ᵐ[P] fun ω => a * h f₁ ω + b * h f₂ ω) ∧
    IsGaussianProcess h P ∧
    (∀ f, Integrable (h f) P ∧ ∫ ω, h f ω ∂P = 0) ∧
    ∀ f₁ f₂ : 𝓓(D, ℝ), ∫ ω, h f₁ ω * h f₂ ω ∂P =
      ∫ x, ∫ y, (Real.log ‖x - y‖⁻¹ + g x y) * f₁ x * f₂ y

end MathlibExt.Probability
