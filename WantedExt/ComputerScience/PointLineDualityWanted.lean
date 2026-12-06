/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.PointLineDuality

namespace Cslib.Algorithms.Lean.Geometry

/-- **Point–line duality.** Each real point `(a, b)` maps to the nonvertical affine line
`y = a*x - b`, and each nonvertical line `y = a*x - b` maps to `(a, b)`. Both assignments
are inverse: applying them twice returns the original point or line. The primal and dual
planes use the same real coordinates. Vertical lines are excluded; horizontal lines are included.

Halperin and Sharir, "Arrangements", *Handbook of Discrete and Computational Geometry*,
3rd ed. (2017), §28.7, https://doi.org/10.1201/9781315119601; Mount,
*CMSC 754: Computational Geometry*, University of Maryland (Spring 2020), Lecture 6,
"Point-Line Duality". -/
public theorem_wanted PointLineDuality.duality_involutive :
    (∀ p q : ℝ × ℝ,
      q ∈ (pointLineDuality p).val.val ↔ q.2 = p.1 * q.1 - p.2) ∧
    (∀ a b : ℝ, pointLineDuality.symm (NonverticalLine.graph a (-b)) = (a, b)) ∧
    (∀ p : ℝ × ℝ, pointLineDuality.symm (pointLineDuality p) = p) ∧
    (∀ ℓ : NonverticalLine, pointLineDuality (pointLineDuality.symm ℓ) = ℓ)

end Cslib.Algorithms.Lean.Geometry
