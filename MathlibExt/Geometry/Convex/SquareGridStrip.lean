/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod

/-! # Cells and two-cell strips in a square grid -/

@[expose] public section

namespace MathlibExt.Geometry

/-- **Square grid cell index.** A cell in a `k` by `k` grid is indexed by its column and row,
each between `0` and `k - 1`. The grid is normalized to unit cells in `[0, k]²`.

Source: A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets
into Plane Subgraphs*, GD 2024, §2, pp. 9:3–9:4, for the square subdivision. The product of
finite index types is this formalization's representation. -/
abbrev SquareGridCell (k : ℕ) := Fin k × Fin k

namespace SquareGridCell

open Set

variable {k : ℕ}

/-- **Closed grid cell.** The closed unit square with lower-left corner at the real casts of
the column and row indices of `a`.

Source: Dumitrescu and Pach, GD 2024, §2, pp. 9:3–9:4, for the square subdivision, normalized
by translating, rotating, and rescaling the grid. -/
def closedBox (a : SquareGridCell k) : Set (ℝ × ℝ) :=
  Icc (a.1.val : ℝ) (a.1.val + 1) ×ˢ Icc (a.2.val : ℝ) (a.2.val + 1)

/-- **Open grid cell.** The interior of the unit cell indexed by `a`, expressed as the
product of the two open coordinate intervals. All four sides are excluded.

Source: Dumitrescu and Pach, GD 2024, §2, verification of Claim 12 (p. 9:6), for the
separation of cell interiors from cell-boundary contacts. -/
def openBox (a : SquareGridCell k) : Set (ℝ × ℝ) :=
  Ioo (a.1.val : ℝ) (a.1.val + 1) ×ˢ Ioo (a.2.val : ℝ) (a.2.val + 1)

/-- **Convexity of a closed grid cell.** A grid cell with its boundary included is convex
in the real plane.

Source: derived here from Mathlib's `convex_Icc` and `Convex.prod`. -/
theorem convex_closedBox (a : SquareGridCell k) : Convex ℝ a.closedBox :=
  (convex_Icc (𝕜 := ℝ) _ _).prod (convex_Icc (𝕜 := ℝ) _ _)

/-- **Two-cell grid strip.** The convex hull over the reals of the union of the two closed
unit cells indexed by `a` and `b`.

Source: Dumitrescu and Pach, GD 2024, §2, p. 9:6, equations (5)–(6), for the convex hulls
of pairs of cells. -/
def strip (a b : SquareGridCell k) : Set (ℝ × ℝ) :=
  convexHull ℝ (a.closedBox ∪ b.closedBox)

/-- **Strip of one repeated cell.** Taking the same cell twice gives that closed cell back.

Source: derived here by convexity of the closed cell. -/
@[simp] theorem strip_self (a : SquareGridCell k) : a.strip a = a.closedBox := by
  rw [strip, union_self]
  exact a.convex_closedBox.convexHull_eq

/-- **Cells whose interiors meet a strip.** List exactly the grid indices whose open cells
have a point in common with the convex hull of the two closed cells indexed by `a` and `b`.
Touching a cell only on its boundary does not include its index.

Source: Dumitrescu and Pach, GD 2024, §2, p. 9:6, per-strip estimate following Claim 12;
here only intersections with cell interiors count. -/
noncomputable def cellsMeetingStrip (a b : SquareGridCell k) : Finset (SquareGridCell k) := by
  classical
  exact Finset.univ.filter fun c ↦ (a.strip b ∩ c.openBox).Nonempty

/-- **Membership in the list of cells meeting a strip.** An index is listed exactly when the
strip contains a point of the corresponding open cell.

Source: derived here by membership in the filter of all grid indices. -/
@[simp] theorem mem_cellsMeetingStrip {a b c : SquareGridCell k} :
    c ∈ a.cellsMeetingStrip b ↔ (a.strip b ∩ c.openBox).Nonempty := by
  classical
  simp [cellsMeetingStrip]

end SquareGridCell
end MathlibExt.Geometry
