/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.OrientationDegree

/-!
# Algebraic degree of planar orientation

The deciding polynomial is uniform over all triples in Cartesian coordinates.
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

open MvPolynomial

/-- **The orientation predicate has algebraic degree two.** With all six Cartesian
coordinates of three real points free, `orientationDet` has total degree two and evaluates
to `(q_x - p_x)(r_y - p_y) - (q_y - p_y)(r_x - p_x)`, the negative of `direction p q r`.
Its value is negative exactly on strict right turns. Collinear triples, including `p = q`,
are not strict right turns.

Two is the least total degree of a polynomial classifying this predicate, and no polynomial
of total degree at most one classifies it. `ClassifiesRightTurns` uses positive values for
right turns; negating a polynomial exchanges the positive and negative sign conventions
without changing its total degree.

Source: ETH Zürich, *Computational Geometry*, autumn 2013 lecture notes, Chapter 5, §5.4,
Proposition 5.13 and Exercise 5.14:
https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%205.pdf. -/
theorem_wanted orientation_algebraic_degree_two :
    orientationDet.totalDegree = 2 ∧
    (∀ p q r : ℝ × ℝ,
      eval (orientationCoords p q r) orientationDet =
          (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ∧
      eval (orientationCoords p q r) orientationDet = -direction p q r ∧
      (eval (orientationCoords p q r) orientationDet < 0 ↔ 0 < direction p q r)) ∧
    (∀ F : MvPolynomial (Fin 6) ℝ, F.totalDegree ≤ 1 → ¬ ClassifiesRightTurns F) ∧
    IsLeast (totalDegree '' {F : MvPolynomial (Fin 6) ℝ | ClassifiesRightTurns F}) 2

end Cslib.Algorithms.Lean.Geometry
