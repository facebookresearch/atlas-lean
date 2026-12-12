/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Matrix.KreissMatrixTheorem
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Batteries.Util.ProofWanted

/-!
# The converse Kreiss matrix bound

The forward implication, including the pseudospectral disc bound, is proved in
`MathlibExt.Analysis.Matrix.KreissMatrixTheorem`. This file states the remaining converse,
using the Euclidean operator norm and a resolvent hypothesis that explicitly excludes spectral
points outside the unit disc. The constant is from L. N. Trefethen, *Finite Difference and
Spectral Methods for Ordinary and Partial Differential Equations*, §4.5, (4.5.8)–(4.5.9).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace MathlibExt.Kreiss

/-- If the exterior resolvent is bounded by `C / (‖z‖ - 1)`, then for each nonnegative
`n` the Euclidean operator norm of `A ^ n` is at most `e * C * min N (n + 1)`, where `N`
is the matrix dimension. Membership in the resolvent set rules out using a totalized inverse
at a singular point. -/
theorem_wanted matrix_pow_le_of_resolvent_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ}
    (hC : ∀ (z : ℂ), 1 < ‖z‖ →
      z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1))
    (n : ℕ) :
    ‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1)

end MathlibExt.Kreiss
