/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmax
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Max

/-!
# First-order rounding error of shifted softmax

The uniform relative infinity-norm error bound for the two-pass shifted evaluation, under
relative errors in subtraction, addition, division, and exponential evaluation. This is a
statement about the operation model, not a model of underflow or a bound on the one-pass
online recurrence.
-/

namespace Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax

/-- **First-order relative error of the shifted softmax.** On a nonempty input, the error
coefficient is the dimension plus two plus twice the input spread. The quadratic remainder
is uniform over every choice of maximizing index and over all allowed operation errors.

This is Blanchard, Higham and Higham, *Accurately computing the log-sum-exp and softmax
functions*, IMA Journal of Numerical Analysis 41(4) (2021), 2311–2330, Theorem 4.3,
equation (4.11) for Algorithm 4.1. The sup norm is the standard norm on finite real tuples. -/
public theorem_wanted exists_relative_error_le {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ k : Fin (n + 1), (∀ i, x i ≤ x k) →
        ∀ e : Errors (n + 1), e.Bounded u →
          ‖Cslib.MachineLearning.softmax x - eval x k e‖ / ‖Cslib.MachineLearning.softmax x‖ ≤
            ((n + 1 : ℕ) + 2 + 2 * (x k - Finset.univ.inf' Finset.univ_nonempty x)) * u +
              C * u ^ 2

end Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax
