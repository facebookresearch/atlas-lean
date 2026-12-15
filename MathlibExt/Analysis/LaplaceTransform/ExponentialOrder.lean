/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential order at positive infinity

A real function is of exponential order when it is eventually bounded by a constant multiple of
an exponential `M * exp (c * t)`. This is the standard growth hypothesis for the existence of the
one-sided Laplace transform; existence also needs regularity, such as local integrability on
`[0, ∞)`.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.1.2)][lebl2026diffyqs]
-/

@[expose] public section

open Real

namespace MathlibExt.Analysis.LaplaceTransform

/-- **Exponential order at positive infinity.** A function `f : ℝ → ℝ` is of exponential order
if there are constants `c ∈ ℝ`, `M > 0` and `T ≥ 0` such that `|f t| ≤ M * exp (c * t)` for every
`t > T`. The exponent `c` is a rate for this bound, not necessarily the least one, and nothing
is required of `f` on `[0, T]` or on the negative half-line: the definition concerns `f` as a
function on `[0, ∞)`.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§6.1.2, p. 296, definition before Theorem 6.1.2)][lebl2026diffyqs], which asks for
`|f(t)| ≤ M e^{ct}` for some constants `M` and `c` and all `t > t₀` for some `t₀`. The positivity
of `M` and the condition `T ≥ 0` are the planned page's normalization; they do not change the
class of functions, since `M` can be enlarged and `T` raised. -/
def HasExponentialOrder (f : ℝ → ℝ) : Prop :=
  ∃ c M T : ℝ, 0 < M ∧ 0 ≤ T ∧ ∀ t > T, |f t| ≤ M * exp (c * t)

end MathlibExt.Analysis.LaplaceTransform
