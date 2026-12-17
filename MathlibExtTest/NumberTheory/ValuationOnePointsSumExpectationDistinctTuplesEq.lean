/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ValuationOnePointsSumExpectationDistinctTuplesEq
import Mathlib.Tactic.NormNum

/-!
# Tests for sums of expectations over distinct tuples

For `f = x * x + y + 1` modulo three, with `k = 2`: the nonsingularity hypothesis holds, the
curve contains `(0, 2)`, the gradients at `(0, 2)` and `(1, 1)` are `(0, 1)` and `(2, 1)`, and
the theorem gives the instance equation. For `f = x + y` modulo three, with `k = 2`: the
nonsingularity hypothesis holds, the curve contains `(0, 0)`, both gradients are constantly
`1`, and the theorem gives the instance equation.
-/

namespace MathlibExtTest.NumberTheory.ValuationOnePointsSumExpectationDistinctTuplesEq

open MvPolynomial

-- The gradients at `(0, 2)` and `(1, 1)` for `x * x + y + 1` modulo three.
example : MvPolynomial.eval ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ)]
    (MvPolynomial.pderiv 0 (X 0 * X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℤ)) = 0 := by
  simp

example : MvPolynomial.eval ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ)]
    (MvPolynomial.pderiv 1 (X 0 * X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℤ)) = 1 := by
  simp

example : MvPolynomial.eval ![((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)]
    (MvPolynomial.pderiv 0 (X 0 * X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℤ)) = 2 := by
  simp

example : MvPolynomial.eval ![((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)]
    (MvPolynomial.pderiv 1 (X 0 * X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℤ)) = 1 := by
  simp

-- The curve for `x * x + y + 1` modulo three is nonempty.
example : ((0, 2) : ℕ × ℕ) ∈ MetaMathlibExt.valuationCurvePoints
    (X 0 * X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℤ) 3 := by
  simp only [MetaMathlibExt.valuationCurvePoints]
  norm_num

-- The theorem for `x * x + y + 1` modulo three with `k = 2`.
example :
    ∑ P ∈ MetaMathlibExt.valuationDistinctTuples (X 0 * X 0 + X 1 + 1) 3 2,
      (MetaMathlibExt.valuationCommonLiftCount (X 0 * X 0 + X 1 + 1) 3 2 P : ℝ) /
        ((3 : ℕ) : ℝ) ^ 2 =
      (MetaMathlibExt.valuationRankTwoTupleCount (X 0 * X 0 + X 1 + 1) 3 2 : ℝ) /
        ((3 : ℕ) : ℝ) ^ 2 +
        (MetaMathlibExt.valuationRankOneTupleCount (X 0 * X 0 + X 1 + 1) 3 2 : ℝ) /
          ((3 : ℕ) : ℝ) := by
  have hnsA : ∀ r < (3 : ℕ), ∀ s < (3 : ℕ), ((3 : ℕ) : ℤ) ∣
      MvPolynomial.eval ![(r : ℤ), s] (X 0 * X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℤ) →
      ¬ (((3 : ℕ) : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s]
        (MvPolynomial.pderiv 0 (X 0 * X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℤ)) ∧
        ((3 : ℕ) : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s]
          (MvPolynomial.pderiv 1 (X 0 * X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℤ))) := by
    intro r _ s _ _
    simp
  exact MetaMathlibExt.sum_expectation_distinct_tuples_eq Nat.prime_three _ hnsA
    (by decide : (1 : ℕ) ≤ 2)

-- Both gradients of `x + y` are constantly `1`.
example (r s : ℕ) : MvPolynomial.eval ![(r : ℤ), (s : ℤ)]
    (MvPolynomial.pderiv 0 (X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) = 1 := by
  simp

example (r s : ℕ) : MvPolynomial.eval ![(r : ℤ), (s : ℤ)]
    (MvPolynomial.pderiv 1 (X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) = 1 := by
  simp

-- The curve for `x + y` modulo three is nonempty.
example : ((0, 0) : ℕ × ℕ) ∈ MetaMathlibExt.valuationCurvePoints
    (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 3 := by
  simp only [MetaMathlibExt.valuationCurvePoints]
  norm_num

-- The theorem for `x + y` modulo three with `k = 2`.
example :
    ∑ P ∈ MetaMathlibExt.valuationDistinctTuples (X 0 + X 1) 3 2,
      (MetaMathlibExt.valuationCommonLiftCount (X 0 + X 1) 3 2 P : ℝ) / ((3 : ℕ) : ℝ) ^ 2 =
      (MetaMathlibExt.valuationRankTwoTupleCount (X 0 + X 1) 3 2 : ℝ) / ((3 : ℕ) : ℝ) ^ 2 +
        (MetaMathlibExt.valuationRankOneTupleCount (X 0 + X 1) 3 2 : ℝ) / ((3 : ℕ) : ℝ) := by
  have hnsB : ∀ r < (3 : ℕ), ∀ s < (3 : ℕ), ((3 : ℕ) : ℤ) ∣
      MvPolynomial.eval ![(r : ℤ), s] (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) →
      ¬ (((3 : ℕ) : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s]
        (MvPolynomial.pderiv 0 (X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) ∧
        ((3 : ℕ) : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s]
          (MvPolynomial.pderiv 1 (X 0 + X 1 : MvPolynomial (Fin 2) ℤ))) := by
    intro r _ s _ _
    simp
  exact MetaMathlibExt.sum_expectation_distinct_tuples_eq Nat.prime_three _ hnsB
    (by decide : (1 : ℕ) ≤ 2)

end MathlibExtTest.NumberTheory.ValuationOnePointsSumExpectationDistinctTuplesEq
