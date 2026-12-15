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

A log-correlated Gaussian field on a bounded open set `D ⊆ ℝ^d`, `d ≥ 1`, is a centred Gaussian
random distribution whose covariance kernel is `K(x, y) = log (1 / |x - y|) + g(x, y)` with `g`
continuous. Such a field has no pointwise values, so it is written as a stochastic process
indexed by test functions. Berestycki and Powell index the field by the Hilbert-space completion
of the smooth compactly supported test functions under `K`; here the index set is the test
functions themselves. The field `h` is linear in the test function almost surely, all its
finite-dimensional distributions are centred Gaussian, and the covariance of `h f₁` and `h f₂` is
`∫∫ K(x, y) f₁(x) f₂(y) dx dy`.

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

/-- **Log-correlated Gaussian field.** Let `d ≥ 1`, let `D` be a bounded open subset of `ℝ^d`,
let `P` be a measure on a sample space and let `h` be a family of real random variables indexed by
the smooth compactly supported test functions on `D`. Then `h` is a log-correlated Gaussian field
if `1 ≤ d`, `D` is bounded, and there is a function `g` on `ℝ^d × ℝ^d`, continuous on `D × D`,
such that:

1. `h` is linear almost surely: `h (a f₁ + b f₂) = a h f₁ + b h f₂` almost surely;
2. `h` is a Gaussian process: all its finite-dimensional distributions are Gaussian;
3. `h` is centred: every `h f` is integrable with mean `0`;
4. its covariance kernel is `K(x, y) = log (1 / |x - y|) + g(x, y)`: for all test functions,
   `E[h f₁ · h f₂]` is the iterated Lebesgue integral
   `∫ (∫ (log (1 / |x - y|) + g(x, y)) f₁(x) f₂(y) dy) dx`.

Continuity of `g` on `D × D` makes it bounded on compact subsets of `D × D`. Since `d ≥ 1`, the
diagonal `x = y` is a null set; on it the integrand uses Lean's conventions `0⁻¹ = 0` and
`log 0 = 0`. The page's domain is read as an open set, as Rhodes and Vargas take it; connectedness
is not imposed.

Source: [N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*
(§3.2, (3.1)–(3.3), pp. 77–78)][berestycki2024gff]. There `D` is a bounded domain and `g` is
continuous on the closure `D̄ × D̄`; the covariance is the double integral `K(f₁, f₂)` (3.2); the
field is indexed by the Hilbert-space completion of the test functions under `K`; and `K` is
assumed strictly positive definite on test functions. The definition keeps the bounded domain
(without connectedness) and the covariance (3.2), written as an iterated integral, but not the
rest: `g` need only be continuous on `D × D`, as on the planned page; the field is indexed by the
test functions themselves; and `K` need not be strictly positive definite.

Source: [R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*
(§2.3, (2.12), p. 13)][rhodes2013gmc]. There `D` is an open subset of `ℝ^d` and the kernel is
`ln₊ (T / |x - y|) + g(x, y)` with `g` continuous and bounded on `D × D`. -/
def IsLogCorrelatedGaussianField {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Opens (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (h : 𝓓(D, ℝ) → Ω → ℝ) : Prop :=
  1 ≤ d ∧ Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin d))) ∧
  ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
    ContinuousOn (Function.uncurry g) ((D : Set (EuclideanSpace ℝ (Fin d))) ×ˢ D) ∧
    (∀ (a b : ℝ) (f₁ f₂ : 𝓓(D, ℝ)),
      h (a • f₁ + b • f₂) =ᵐ[P] fun ω => a * h f₁ ω + b * h f₂ ω) ∧
    IsGaussianProcess h P ∧
    (∀ f, Integrable (h f) P ∧ ∫ ω, h f ω ∂P = 0) ∧
    ∀ f₁ f₂ : 𝓓(D, ℝ), ∫ ω, h f₁ ω * h f₂ ω ∂P =
      ∫ x, ∫ y, (Real.log ‖x - y‖⁻¹ + g x y) * f₁ x * f₂ y

end MathlibExt.Probability
