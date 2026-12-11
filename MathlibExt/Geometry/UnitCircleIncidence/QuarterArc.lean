/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation

/-!
# Quarter arcs of unit circles

The unit circle centred at `c ∈ ℝ × ℝ` splits into four closed quarter arcs, one per closed
quadrant around `c`. Each quarter arc is the graph of a continuous function of the abscissa over an
interval of length one, and quarter arcs of the same quadrant on two distinct unit circles meet in at
most one point: if they met in two points `p ≠ q`, the rhombus `c p d q` would give
`p - c = d - q`, a vector lying in the quadrant and in its opposite.

## Main definitions

* `UnitCircleIncidence.OnUnitCircle c p`: `p` is at Euclidean distance one from `c`.
* `UnitCircleIncidence.InQuarter k c p`: `p` lies on the `k`-th quarter arc of the unit circle
  centred at `c`.

## Main results

* `UnitCircleIncidence.inQuarter_iff`: a quarter arc is the graph of `quarterHeight k c` over
  `quarterInterval k c`.
* `UnitCircleIncidence.inQuarter_inter_subsingleton`: same-quadrant quarter arcs of distinct unit
  circles meet in at most one point.
* `UnitCircleIncidence.card_common_centers_le_two`: at most two unit circles pass through two
  distinct points.
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitCircleIncidence

open Set

/-- **Unit circle.** The point `p` lies on the unit circle centred at `c`:
`(p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = 1`. -/
def OnUnitCircle (c p : ℝ × ℝ) : Prop := (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = 1

/-- The horizontal sign of the `k`-th closed quadrant: `1, -1, -1, 1` for `k = 0, 1, 2, 3`. -/
def quarterSignX : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The vertical sign of the `k`-th closed quadrant: `1, 1, -1, -1` for `k = 0, 1, 2, 3`. -/
def quarterSignY : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- **Quarter arc.** The point `p` lies on the `k`-th closed quarter arc of the unit circle centred
at `c`: `OnUnitCircle c p`, `0 ≤ quarterSignX k * (p.1 - c.1)` and
`0 ≤ quarterSignY k * (p.2 - c.2)`. -/
def InQuarter (k : Fin 4) (c p : ℝ × ℝ) : Prop :=
  OnUnitCircle c p ∧ 0 ≤ quarterSignX k * (p.1 - c.1) ∧ 0 ≤ quarterSignY k * (p.2 - c.2)

/-- The height of the `k`-th quarter arc above the abscissa `x`:
`c.2 + quarterSignY k * √(1 - (x - c.1) ^ 2)`. -/
noncomputable def quarterHeight (k : Fin 4) (c : ℝ × ℝ) (x : ℝ) : ℝ :=
  c.2 + quarterSignY k * Real.sqrt (1 - (x - c.1) ^ 2)

/-- The abscissae of the `k`-th quarter arc: the `x` with
`0 ≤ quarterSignX k * (x - c.1) ≤ 1`. -/
def quarterInterval (k : Fin 4) (c : ℝ × ℝ) : Set ℝ :=
  {x | 0 ≤ quarterSignX k * (x - c.1) ∧ quarterSignX k * (x - c.1) ≤ 1}

/-- A point lies on the `k`-th quarter arc exactly when its abscissa lies in `quarterInterval k c`
and its ordinate is `quarterHeight k c` of its abscissa. -/
theorem inQuarter_iff {k : Fin 4} {c p : ℝ × ℝ} :
    InQuarter k c p ↔ p.1 ∈ quarterInterval k c ∧ p.2 = quarterHeight k c p.1 := by
  sorry

theorem continuous_quarterHeight (k : Fin 4) (c : ℝ × ℝ) : Continuous (quarterHeight k c) := by
  sorry

/-- `quarterInterval k c` is order-connected: it contains the interval between two of its points. -/
theorem Icc_subset_quarterInterval {k : Fin 4} {c : ℝ × ℝ} {a b : ℝ}
    (ha : a ∈ quarterInterval k c) (hb : b ∈ quarterInterval k c) :
    Icc a b ⊆ quarterInterval k c := by
  sorry

theorem InQuarter.onUnitCircle {k : Fin 4} {c p : ℝ × ℝ} (h : InQuarter k c p) :
    OnUnitCircle c p :=
  h.1

/-- Two points of the same quarter arc with the same abscissa are equal. -/
theorem InQuarter.eq_of_fst_eq {k : Fin 4} {c p q : ℝ × ℝ} (hp : InQuarter k c p)
    (hq : InQuarter k c q) (h : p.1 = q.1) : p = q := by
  sorry

/-- Every point of a unit circle lies on one of its four quarter arcs. -/
theorem exists_inQuarter {c p : ℝ × ℝ} (h : OnUnitCircle c p) : ∃ k, InQuarter k c p := by
  sorry

/-- Quarter arcs of the same quadrant on two distinct unit circles meet in at most one point. -/
theorem inQuarter_inter_subsingleton {k : Fin 4} {c d : ℝ × ℝ} (hcd : c ≠ d) :
    {p | InQuarter k c p ∧ InQuarter k d p}.Subsingleton := by
  sorry

open Classical in
/-- At most two unit circles with centres in `Q` pass through two distinct points `p` and `q`. -/
theorem card_common_centers_le_two {p q : ℝ × ℝ} (hpq : p ≠ q) (Q : Finset (ℝ × ℝ)) :
    (Q.filter fun c => OnUnitCircle c p ∧ OnUnitCircle c q).card ≤ 2 := by
  sorry

end MathlibExt.Geometry.UnitCircleIncidence
