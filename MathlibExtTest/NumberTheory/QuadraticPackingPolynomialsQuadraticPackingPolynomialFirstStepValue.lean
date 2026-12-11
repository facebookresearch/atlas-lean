/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticPackingPolynomialsQuadraticPackingPolynomialFirstStepValue
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.QuadraticPackingPolynomialsShearedCriterion

/-!
# Tests for the first step value and sheared form

The slope-`12/7` quadratic packing polynomial has positive step difference `3` and
first height `1`. Applying `MetaMathlibExt.quadraticPackingPolynomial_first_step_value`
gives first-step value `5` and the sheared formula with horizontal linear coefficient `-2`.

## Main results

The example below exercises both conclusions of
`MetaMathlibExt.quadraticPackingPolynomial_first_step_value` on this polynomial.

## References

Brandt and Gjaldbæk, *Classification of Quadratic Packing Polynomials on
Sectors of R^2*, INTEGERS 25 (2025), Article A81.
-/

namespace MathlibExtTest.NumberTheory

namespace QuadraticPackingPolynomialsQuadraticPackingPolynomialFirstStepValue

open MetaMathlibExt

example :
    let P : ℝ → ℝ → ℝ := fun x y =>
      6 * (x - y / 2) * (x - y / 2 - 3 / 2) + x + y + 2
    P 2 1 = 5 ∧ ∀ x y, P (x + y / 2) y = 6 * x * (x - 1) - 2 * x + 3 / 2 * y + 2 := by
  dsimp only
  have hP : IsQuadraticPackingPolynomial (sectorLatticePoints ((12 : ℝ) / 7))
      (fun x y => 6 * (x - y / 2) * (x - y / 2 - 3 / 2) + x + y + 2) := by
    apply (isQuadraticPackingPolynomial_image_shear_iff (1 / 2)).mp
    convert isQuadraticPackingPolynomial_sheared_example_twelve_sevenths using 1
    funext x y
    ring
  have h := quadraticPackingPolynomial_first_step_value (m := 7) (n := 12) (k := 3)
    (by decide) (by decide) (by decide) hP (by decide)
    consecutiveStepDifference_example_twelve_sevenths
  have hy : staircaseFirstHeight 7 12 3 = 1 :=
    QuadraticPackingConstantTerm.first_height_eq_of_zmod (by decide) (by decide)
      (by decide) (by decide) (by decide)
  constructor
  · convert h.1 using 1 <;> norm_num [hy, show Nat.gcd (7 - 1) 12 = 6 by decide]
  · intro x y
    convert h.2 x y using 1 <;>
      norm_num [hy, show Nat.gcd (7 - 1) 12 = 6 by decide] <;> ring

end QuadraticPackingPolynomialsQuadraticPackingPolynomialFirstStepValue

end MathlibExtTest.NumberTheory
