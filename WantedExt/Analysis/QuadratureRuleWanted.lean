/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.QuadratureRule

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace MetaMathlibExt

/-- **Weighted quadrature rule.** A weight `W` on `(a, b)` has finite absolute moments.
Bounded functions whose restrictions to `(a, b)` are a.e. strongly measurable are integrable
against `W`; this sufficient condition includes continuous functions on `[a, b]` and finite
step functions. A rule `Q` with `n + 1` nodes in `[a, b]` approximates the weighted integral
of an admissible function `f` by `Q.eval f`, the sum of its node values times real coefficients.
Admissibility means boundedness on `[a, b]` and integrability of `f * W.weight`; the
measurability condition below is only a sufficient condition for that integrability.
Exactness through degree `m` is equivalent to matching moments of orders `0` through `m`.
The constant-one weight gives the unweighted integral. The weight is continuous only on the
open interval and may be unbounded at the endpoints.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics,
University of Maryland, version of 4 January 2021, Section 6.2, (6.7)–(6.9); Section 6.4.1,
polynomial exactness and linearity; Section 6.6, weight functions and (6.27).
https://www.math.umd.edu/~dlevy/resources/notes.pdf -/
theorem_wanted QuadratureRule.specification {a b : ℝ} {n : ℕ}
    (W : QuadratureWeight a b) (Q : QuadratureRule a b (n + 1)) :
    (∀ k : ℕ, Integrable (fun x : Ioo a b ↦ |(x : ℝ)| ^ k * W.weight x)
      (Measure.comap Subtype.val (volume : Measure ℝ))) ∧
    (∀ (f : ℝ → ℝ) (C : ℝ), (∀ x ∈ Icc a b, |f x| ≤ C) →
      AEStronglyMeasurable (fun x : Ioo a b ↦ f x)
        (Measure.comap Subtype.val (volume : Measure ℝ)) →
      Integrable (fun x : Ioo a b ↦ f x * W.weight x)
        (Measure.comap Subtype.val (volume : Measure ℝ))) ∧
    (∀ m : ℕ, Q.ExactUpTo W m ↔
      ∀ k ≤ m, Q.eval (fun x ↦ x ^ k) = W.weightedIntegral (fun x ↦ x ^ k)) ∧
    (∀ f : ℝ → ℝ, (QuadratureWeight.one W.lt).weightedIntegral f = ∫ x in Ioo a b, f x)

end MetaMathlibExt
