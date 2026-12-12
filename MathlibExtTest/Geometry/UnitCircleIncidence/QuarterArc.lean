/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.UnitCircleIncidence.QuarterArc

namespace MathlibExt.Geometry.UnitCircleIncidence

/-- The point `(1, 0)` lies on the first quarter arc of the unit circle centred at the origin. -/
example : InQuarter 0 (0, 0) (1, 0) := ⟨by norm_num [OnUnitCircle], by norm_num [quarterSignX],
  by norm_num [quarterSignY]⟩

/-- On a quarter arc the ordinate is the arc height of the abscissa. -/
example {k : Fin 4} {c p : ℝ × ℝ} (h : InQuarter k c p) : p.2 = quarterHeight k c p.1 :=
  (inQuarter_iff.mp h).2

/-- Two unit circles meet the same quadrant's quarter arcs in at most one common point. -/
example {k : Fin 4} {p q : ℝ × ℝ} (hp : InQuarter k (0, 0) p ∧ InQuarter k (1, 1) p)
    (hq : InQuarter k (0, 0) q ∧ InQuarter k (1, 1) q) : p = q :=
  inQuarter_inter_subsingleton (by simp) hp hq

/-- The unit circles through `(0, 0)` and `(1, 0)` form a rhombus with them. -/
example {c d : ℝ × ℝ} (hc : OnUnitCircle c (0, 0) ∧ OnUnitCircle c (1, 0))
    (hd : OnUnitCircle d (0, 0) ∧ OnUnitCircle d (1, 0)) (hcd : c ≠ d) :
    c + d = (1, 0) := by
  have := add_eq_add_of_onUnitCircle hc.1 hc.2 hd.1 hd.2 hcd (by simp)
  simpa using this.symm

open Classical in
/-- At most two centres of unit circles through two distinct points. -/
example (Q : Finset (ℝ × ℝ)) :
    (Q.filter fun c => OnUnitCircle c (0, 0) ∧ OnUnitCircle c (1, 0)).card ≤ 2 :=
  card_common_centers_le_two (p := (0, 0)) (q := (1, 0)) (by simp) Q

end MathlibExt.Geometry.UnitCircleIncidence
