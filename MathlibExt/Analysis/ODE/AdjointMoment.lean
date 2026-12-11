/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# A terminal-data moment identity for a first-order variation

Testing a scalar inhomogeneous equation against a solution of the backward homogeneous
adjoint converts its source moment into two endpoint values.
-/

@[expose] public section

open MeasureTheory Set

namespace ScalarVariation

/-- **Adjoint moment of a scalar variation.**
For real `a ≤ b`, let the real-valued functions `y` and `w` be continuous on `[a,b]`.
Suppose `y' = p y + q` and `w' = -p w` on `(a,b)` and `q w` is interval-integrable.
Then the integral of `q w` from `a` to `b` is `y(b)w(b) - y(a)w(a)`.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, §2.2, (2.8)–(2.12),
https://arxiv.org/abs/2509.04850v1. The scalar identity with variable `p` and arbitrary
endpoints is derived here; it does not assert a spatial integration-by-parts formula. -/
theorem integral_source_mul_adjoint {a b : ℝ} (hab : a ≤ b) {y w p q : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hdy : ∀ t ∈ Ioo a b, HasDerivAt y (p t * y t + q t) t)
    (hdw : ∀ t ∈ Ioo a b, HasDerivAt w (-(p t * w t)) t)
    (hint : IntervalIntegrable (fun t => q t * w t) volume a b) :
    ∫ t in a..b, q t * w t = y b * w b - y a * w a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hy.mul hw) _ hint
  intro t ht
  exact ((hdy t ht).mul (hdw t ht)).congr_deriv (by ring)

end ScalarVariation
