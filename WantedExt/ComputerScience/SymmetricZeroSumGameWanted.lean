/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SymmetricZeroSumGame

open Matrix Convexity

namespace MathlibExt.GameTheory

/-- A finite nonempty symmetric zero-sum game over a linearly ordered field has value zero,
attained at a symmetric saddle point. Its solutions are precisely the mixed strategies `z`
with `P *ᵥ z.weights ≥ 0` componentwise. `StdSimplex` supplies nonnegative weights summing to one.
Symmetry means `Pᵀ = -P`; the row player pays the column player, so the row minimizes and the
column maximizes the payoff. Each pure row facing a solution therefore pays at least zero.

Source: Ilan Adler, "The equivalence of linear programs and zero-sum games",
International Journal of Game Theory 42(1), 165–177 (2013), p. 166, equation (3), the preceding
definition, and Theorem 1. The finite nonempty action set is explicit; the ordered-field
formulation extends the real statement by expressing value through an attained saddle payoff. -/
public theorem_wanted symmetric_zero_sum_game_value_and_solutions
    {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [Nonempty ι] (P : Matrix ι ι K) (hP : Pᵀ = -P) :
    (∀ z : StdSimplex K ι,
      IsSymmetricZeroSumSolution P z ↔ ∀ i, 0 ≤ (P *ᵥ z.weights) i) ∧
    ∃ z : StdSimplex K ι, IsSymmetricZeroSumSolution P z ∧
      IsSaddlePointOn Set.univ Set.univ
        (fun p q : StdSimplex K ι => p.weights ⬝ᵥ (P *ᵥ q.weights)) z z ∧
      z.weights ⬝ᵥ (P *ᵥ z.weights) = 0

end MathlibExt.GameTheory
