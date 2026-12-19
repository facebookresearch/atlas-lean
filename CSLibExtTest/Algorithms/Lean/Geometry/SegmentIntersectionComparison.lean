/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersectionComparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Cslib.Algorithms.Lean.Geometry

private def oppositeDenominators : Fin 2 → Fin 4 → ℝ × ℝ :=
  ![![(0, 0), (2, 2), (0, 2), (2, 0)], ![(4, 2), (0, 0), (0, 2), (4, 0)]]

-- The intersections are (1, 1) and (2, 1). With opposite denominator signs the
-- horizontal gap is positive, yet the first intersection is lexicographically smaller.
example :
    let ev := evalIntersectionPolynomial oppositeDenominators
    ev (intersectionDenominator 0) = 8 ∧ ev (intersectionDenominator 1) = -16 ∧
      ev (intersectionComparisonGap false) = 128 ∧
      intersectionGapIsLess (ev (intersectionComparisonGap false))
        (ev (intersectionDenominator 0)) (ev (intersectionDenominator 1)) := by
  norm_num [oppositeDenominators, evalIntersectionPolynomial, intersectionComparisonCoords,
    intersectionDenominator, intersectionComparisonGap, intersectionNumerator, intersectionGapIsLess]

private def horizontalTie : Fin 2 → Fin 4 → ℝ × ℝ :=
  ![![(0, 0), (2, 2), (0, 2), (2, 0)], ![(1, 0), (1, 4), (0, 3), (2, 3)]]

-- A vertical supporting line is allowed. Both intersections have horizontal
-- coordinate 1, so the vertical comparison distinguishes (1, 1) from (1, 3).
example :
    let ev := evalIntersectionPolynomial horizontalTie
    ev (intersectionComparisonGap false) = 0 ∧ ev (intersectionComparisonGap true) = -128 ∧
      intersectionGapIsLess (ev (intersectionComparisonGap true))
        (ev (intersectionDenominator 0)) (ev (intersectionDenominator 1)) := by
  norm_num [horizontalTie, evalIntersectionPolynomial, intersectionComparisonCoords,
    intersectionDenominator, intersectionComparisonGap, intersectionNumerator, intersectionGapIsLess]

private def identicalIntersections : Fin 2 → Fin 4 → ℝ × ℝ :=
  ![![(0, 0), (2, 2), (0, 2), (2, 0)], ![(2, 2), (0, 0), (0, 2), (2, 0)]]

-- Reversing a segment changes the denominator sign, not its intersection.
example :
    let ev := evalIntersectionPolynomial identicalIntersections
    ev (intersectionComparisonGap false) = 0 ∧ ev (intersectionComparisonGap true) = 0 := by
  norm_num [identicalIntersections, evalIntersectionPolynomial, intersectionComparisonCoords,
    intersectionDenominator, intersectionComparisonGap, intersectionNumerator]

private def parallelLines : Fin 2 → Fin 4 → ℝ × ℝ :=
  ![![(0, 0), (2, 0), (0, 1), (2, 1)], ![(0, 0), (2, 2), (0, 2), (2, 0)]]

-- Parallel lines are detected by a zero denominator, outside the theorem's domain.
example : evalIntersectionPolynomial parallelLines (intersectionDenominator 0) = 0 := by
  norm_num [parallelLines, evalIntersectionPolynomial, intersectionComparisonCoords,
    intersectionDenominator]

private def oppositeIntersections : Fin 2 → ℝ × ℝ := ![(1, 1), (2, 1)]

-- Apply the theorem to actual closed segments, using their midpoints as witnesses.
example :
    let ev := evalIntersectionPolynomial oppositeDenominators
    let g := ev (intersectionComparisonGap false)
    (oppositeIntersections 0).1 < (oppositeIntersections 1).1 ↔
      intersectionGapIsLess g (ev (intersectionDenominator 0)) (ev (intersectionDenominator 1)) := by
  have hf (i : Fin 2) : oppositeIntersections i ∈
      segment ℝ (oppositeDenominators i 0) (oppositeDenominators i 1) := by
    fin_cases i <;> refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
      ext <;> norm_num [oppositeIntersections, oppositeDenominators, smul_eq_mul]
  have hs (i : Fin 2) : oppositeIntersections i ∈
      segment ℝ (oppositeDenominators i 2) (oppositeDenominators i 3) := by
    fin_cases i <;> refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
      ext <;> norm_num [oppositeIntersections, oppositeDenominators, smul_eq_mul]
  have hd (i : Fin 2) : evalIntersectionPolynomial oppositeDenominators (intersectionDenominator i) ≠ 0 := by
    fin_cases i <;> norm_num [oppositeDenominators, evalIntersectionPolynomial,
      intersectionComparisonCoords, intersectionDenominator]
  have hx : (oppositeIntersections 0).1 ≠ (oppositeIntersections 1).1 := by
    norm_num [oppositeIntersections]
  have hg : evalIntersectionPolynomial oppositeDenominators (intersectionComparisonGap false) ≠ 0 := by
    norm_num [oppositeDenominators, evalIntersectionPolynomial, intersectionComparisonCoords,
      intersectionDenominator, intersectionComparisonGap, intersectionNumerator]
  simpa only [hx, hg, false_and, or_false] using
    (segment_intersection_comparison_degree_le_five oppositeDenominators oppositeIntersections
      hf hs hd).2.2.2.2

-- The nonnegative bound at the quoted scale uses at most 2^53 in absolute value.
example (z : Fin 2 × Fin 8 → ℤ) (v : Bool) (h₀ : ∀ i, 0 ≤ z i) (h₁ : ∀ i, z i ≤ 1024) :
    |MvPolynomial.eval z (intersectionComparisonGap v)| ≤ (2 : ℤ) ^ 53 := by
  have h := (abs_eval_intersectionComparisonGap_le z v 1024 (by norm_num)
    (fun i ↦ by simpa only [abs_of_nonneg (h₀ i)] using h₁ i)).2 h₀
  norm_num at h ⊢
  exact h

end Cslib.Algorithms.Lean.Geometry
