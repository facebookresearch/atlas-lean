/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import MathlibExt.Geometry.SegmentVisibilitySharedDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Monotone.Defs

@[expose] public section

namespace MathlibExt.Geometry.MonotonePolygons

open MathlibExt.Geometry.SegmentVisibilityShared
open Cslib.Algorithms.Lean.Geometry (cross)

/-- Coordinate of the orthogonal projection onto the line `o + ℝ • d`, for `d ≠ 0`.
The projected point is `o + projectionCoordinate o d p • d`. -/
noncomputable def projectionCoordinate (o d p : ℝ × ℝ) : ℝ :=
  ((p.1 - o.1) * d.1 + (p.2 - o.2) * d.2) / (d.1 ^ 2 + d.2 ^ 2)

/-- The first `k` boundary edges, starting at `a`, in the given cyclic order. -/
def forwardChain {n : ℕ} (v : Fin n → ℝ × ℝ) (a : Fin n) (k : ℕ) :
    Fin (k + 1) → ℝ × ℝ :=
  fun j => v ((finRotate n)^[j.val] a)

/-- The first `k` boundary edges, starting at `a`, in the reverse cyclic order. -/
def backwardChain {n : ℕ} (v : Fin n → ℝ × ℝ) (a : Fin n) (k : ℕ) :
    Fin (k + 1) → ℝ × ℝ :=
  fun j => v (((finRotate n).symm)^[j.val] a)

/-- Twice the signed shoelace area of the closed vertex sequence `v`: the sum over `i` of the
cross product `cross (vᵢ, vᵢ₊₁)`, indices taken modulo `n`. -/
noncomputable def signedArea2 {n : ℕ} (v : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i, cross (v i) (v (finRotate n i))

/-- Vertex `i` of `v` passes the reflex test when
`signedArea2 v · cross (vᵢ − vᵢ₋₁, vᵢ₊₁ − vᵢ) < 0` (indices modulo `n`): the turn at `vᵢ` has
the sign opposite to the shoelace area. For a simple polygon this test is meant to pick out the
reflex vertices (interior angle greater than `π`); this declaration does not prove that. -/
noncomputable def IsReflexVertex {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  signedArea2 v *
    cross (v i - v ((finRotate n).symm i)) (v (finRotate n i) - v i) < 0

/-- The four predicates of the definitions of monotone polygons. A chain `p` is monotone along
the line through `o` with direction `d ≠ 0` when the coordinates of its vertices' orthogonal
projections onto that line are weakly increasing or weakly decreasing. A polygon `v` is monotone
along that line when it is simple and some two of its vertices split its boundary into two such
chains. It is `y`-monotone when it is monotone along the `y`-axis. An interior cusp is a vertex
of a simple polygon that passes the reflex test and whose two neighbours are both no higher, or
both no lower, than it. -/
structure Definitions where
  chainMonotone : ∀ {k : ℕ}, (Fin k → ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop
  polygonMonotone : ∀ {n : ℕ}, (Fin n → ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop
  yMonotone : ∀ {n : ℕ}, (Fin n → ℝ × ℝ) → Prop
  interiorCusp : ∀ {n : ℕ}, (Fin n → ℝ × ℝ) → Fin n → Prop
  chainMonotone_iff : ∀ {k : ℕ} (p : Fin k → ℝ × ℝ) (o d : ℝ × ℝ), d ≠ 0 →
    (chainMonotone p o d ↔
      Monotone (fun j => projectionCoordinate o d (p j)) ∨
      Antitone (fun j => projectionCoordinate o d (p j)))
  polygonMonotone_iff : ∀ {n : ℕ} (v : Fin n → ℝ × ℝ) (o d : ℝ × ℝ), d ≠ 0 →
    (polygonMonotone v o d ↔ IsSimplePolygon v ∧
      ∃ (a : Fin n) (k : ℕ), 0 < k ∧ k < n ∧
        chainMonotone (forwardChain v a k) o d ∧
        chainMonotone (backwardChain v a (n - k)) o d)
  yMonotone_iff : ∀ {n : ℕ} (v : Fin n → ℝ × ℝ),
    (yMonotone v ↔ polygonMonotone v (0, 0) (0, 1))
  interiorCusp_iff : ∀ {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n),
    (interiorCusp v i ↔ IsSimplePolygon v ∧ IsReflexVertex v i ∧
      (((v ((finRotate n).symm i)).2 ≤ (v i).2 ∧ (v (finRotate n i)).2 ≤ (v i).2) ∨
       ((v i).2 ≤ (v ((finRotate n).symm i)).2 ∧ (v i).2 ≤ (v (finRotate n i)).2)))

/-- **Monotone polygons.** Specify monotone chains by weak order of orthogonal projections,
monotone simple polygons by their two cyclic boundary chains, `y`-monotonicity by the `y`-axis,
and interior cusps by reflexness and weak local height extrema. A line is represented by a
point `o` and a nonzero direction `d`; either orientation along it is allowed. The forward
chain of `k` edges and backward chain of `n - k` edges have the same start and end vertices
and together traverse the entire boundary. Reflexness uses the signed shoelace orientation.

Sources: J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987,
Chapter 1, §1.3.2; D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020 lecture notes, Lecture 5, "Monotone Polygons". -/
def_wanted monotonePolygonDefinitions : Definitions

end MathlibExt.Geometry.MonotonePolygons
