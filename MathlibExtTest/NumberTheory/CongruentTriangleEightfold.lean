/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CongruentTriangleEightfold
import Mathlib.Tactic

#print axioms WeierstrassCurve.Affine.congruent_triangle_eightfold_torsion_orbit

open WeierstrassCurve WeierstrassCurve.Affine

namespace CongruentTriangleEightfoldTest

private lemma ns {x y : ℚ} (h : y ^ 2 = x ^ 3 - 36 * x) (h' : y ≠ 0 ∨ 3 * x ^ 2 - 36 ≠ 0) :
    (congruentNumberCurve (6 : ℚ)).toAffine.Nonsingular x y := by
  rw [nonsingular_iff, equation_iff]
  simp only [congruentNumberCurve]
  refine ⟨by linear_combination h, ?_⟩
  rcases h' with h' | h'
  · right; intro e; apply h'; linear_combination e / 2
  · left; intro e; apply h'; linear_combination -e

/-- The side triple read off a point, as in the theorem (`0` at infinity). -/
private noncomputable def rd : Point (congruentNumberCurve (6 : ℚ)).toAffine → ℚ × ℚ × ℚ
  | .zero => 0
  | .some X Y _ => ((X ^ 2 - 6 ^ 2) / Y, 2 * 6 * X / Y, (X ^ 2 + 6 ^ 2) / Y)

private lemma h12 : (congruentNumberCurve (6 : ℚ)).toAffine.Nonsingular 12 36 :=
  ns (by norm_num) (by norm_num)
private lemma h0 : (congruentNumberCurve (6 : ℚ)).toAffine.Nonsingular 0 0 :=
  ns (by norm_num) (by norm_num)
private lemma h6 : (congruentNumberCurve (6 : ℚ)).toAffine.Nonsingular 6 0 :=
  ns (by norm_num) (by norm_num)
private lemma hm6 : (congruentNumberCurve (6 : ℚ)).toAffine.Nonsingular (-6) 0 :=
  ns (by norm_num) (by norm_num)

-- Conrad's `n = 6`, `P = (12,36)`: the group sums with the three two-torsion points are
-- `(-3,9)`, `(18,-72)` and `(-2,-8)`, with signed triples `(-3,-4,5)`, `(-4,-3,-5)`, `(4,3,-5)`.
example : ∃ (a : (congruentNumberCurve (6 : ℚ)).toAffine.Nonsingular (-3) 9)
    (b : (congruentNumberCurve (6 : ℚ)).toAffine.Nonsingular 18 (-72))
    (c : (congruentNumberCurve (6 : ℚ)).toAffine.Nonsingular (-2) (-8)),
    Point.some 12 36 h12 + Point.some 0 0 h0 = Point.some (-3) 9 a ∧
    Point.some 12 36 h12 + Point.some 6 0 h6 = Point.some 18 (-72) b ∧
    Point.some 12 36 h12 + Point.some (-6) 0 hm6 = Point.some (-2) (-8) c ∧
    rd (Point.some (-3) 9 a) = (-3, -4, 5) ∧ rd (Point.some 18 (-72) b) = (-4, -3, -5) ∧
    rd (Point.some (-2) (-8) c) = (4, 3, -5) := by
  refine ⟨ns (by norm_num) (by norm_num), ns (by norm_num) (by norm_num),
    ns (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Point.add_of_X_ne (by norm_num), Point.some.injEq]
    norm_num [addX, addY, negY, negAddY, slope_of_X_ne, congruentNumberCurve]
  · rw [Point.add_of_X_ne (by norm_num), Point.some.injEq]
    norm_num [addX, addY, negY, negAddY, slope_of_X_ne, congruentNumberCurve]
  · rw [Point.add_of_X_ne (by norm_num), Point.some.injEq]
    norm_num [addX, addY, negY, negAddY, slope_of_X_ne, congruentNumberCurve]
  all_goals norm_num [rd]

-- The public table at the same point: its eight signed rows, eight distinct points, and the
-- exclusion of infinity and of the three points with `y = 0` from the fiber.
example :
    let p := Point.some 12 36 h12
    let L := [p, p + .some 0 0 h0, p + .some 6 0 h6, p + .some (-6) 0 hm6,
      -p, -(p + .some 0 0 h0), -(p + .some 6 0 h6), -(p + .some (-6) 0 hm6)]
    L.map rd = [(3, 4, 5), (-3, -4, 5), (-4, -3, -5), (4, 3, -5), (-3, -4, -5), (3, 4, -5),
      (4, 3, 5), (-4, -3, 5)] ∧ L.Nodup ∧ Point.zero ∉ L ∧ Point.some 0 0 h0 ∉ L ∧
      Point.some 6 0 h6 ∉ L ∧ Point.some (-6) 0 hm6 ∉ L := by
  intro p L
  obtain ⟨T₀, Tp, Tm, a₀, ap, am, e₀, ep, em, H⟩ :=
    congruent_triangle_eightfold_torsion_orbit (n := 6) (by norm_num) (by norm_num) h12
  subst e₀ ep em
  dsimp only at H
  obtain ⟨tab, nd, fib⟩ := H
  refine ⟨?_, nd, ?_, ?_, ?_, ?_⟩
  · refine tab.trans ?_
    simp only [List.cons.injEq, Prod.mk.injEq, and_true]
    norm_num
  all_goals intro m; have := (fib _).mp m; norm_num at this
