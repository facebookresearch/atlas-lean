/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Privacy.DiscreteLaplace
public import MathlibExt.Probability.Distributions.Laplace

/-!
# The discrete Laplace distribution

A characterization of the existing two-sided geometric probability mass function and its
positive-scale additive mechanism. The continuous law `ProbabilityTheory.laplaceMeasure`
is background for the scale terminology; no comparison between the two laws is asserted.
-/

@[expose] public section

open CSLibExt.Privacy.DiscreteMechanisms
open scoped ENNReal

universe u

namespace Cslib.Crypto.Privacy

/-- **The discrete Laplace (two-sided geometric) distribution.** For `0 ≤ α < 1`, a
probability mass function on all integers is `twoSidedGeometric α hα` exactly when its mass
at every `z` is `((1 - α) / (1 + α)) * α ^ z.natAbs`. The parameter type encodes
nonnegativity, and `PMF` includes normalization. The natural exponent includes `α = 0`,
with `0 ^ 0 = 1`, giving the point mass at zero.

For scale `s > 0`, the decay `α = exp (-1 / s)` defines the discrete Laplace law.
For any integer-valued query `f`, the geometric mechanism releases `f x + Z`: its law is
the image of this noise law under `z ↦ f x + z`, agreeing with `geomMech` at budget `1 / s`.
The positive-scale hypothesis is the standard scale condition in the cited definition.

Sources: Arpita Ghosh, Tim Roughgarden, and Mukund Sundararajan,
*Universally Utility-Maximizing Privacy Mechanisms*, SIAM Journal on Computing 41(6),
2012, Example 2.1, equation (1); Clément L. Canonne, Gautam Kamath, and Thomas Steinke,
*The Discrete Gaussian for Differential Privacy*, Advances in Neural Information Processing
Systems 33, 2020, Definition 10. -/
theorem_wanted discreteLaplace_characterization (α : ℝ≥0∞) (hα : α < 1) :
    (∀ p : PMF ℤ, p = twoSidedGeometric α hα ↔
      ∀ z : ℤ, p z = (1 - α) / (1 + α) * α ^ z.natAbs) ∧
    (∀ (s : ℝ) (hs : 0 < s), α = ENNReal.ofReal (Real.exp (-1 / s)) →
      ∀ (D : Type u) (f : D → ℤ) (x : D),
        (twoSidedGeometric α hα).map (fun z ↦ f x + z) =
          geomMech f (1 / s) (one_div_pos.mpr hs) x)

end Cslib.Crypto.Privacy
