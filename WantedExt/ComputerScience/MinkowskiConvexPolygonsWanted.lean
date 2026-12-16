/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.MinkowskiConvexPolygons

public section

open scoped Pointwise

namespace Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons

open Cslib.Algorithms.Lean

/-- Orient a cyclic boundary using its first three vertices; reverse a clockwise input. -/
noncomputable def normalizedBoundary {n : ℕ} (p : TangentPolygon ℝ n) : TangentPolygon ℝ n := by
  classical
  exact if direction (p.toArray[0]?.getD 0) (p.toArray[1]?.getD 0)
      (p.toArray[2]?.getD 0) < 0 then p else p.reverse

/-- Scan edge directions, retaining the index of the least angle. Each iteration reserves
20 elementary operations for the angular comparison, list access and index increment. -/
@[expose] noncomputable def scanFirstEdge (i : ℕ) (best : ℕ × (ℝ × ℝ)) :
    List (ℝ × ℝ) → TimeM ℕ (ℕ × (ℝ × ℝ)) := by
  classical
  exact fun es => match es with
    | [] => ⟨best, 1⟩
    | e :: es => do
      TimeM.tick 20
      scanFirstEdge (i + 1) (if Earlier e best.2 then (i, e) else best) es

/-- Find the starting edge by one scan, rather than sorting a cyclic boundary. -/
@[expose] noncomputable def firstEdgeIndex (es : List (ℝ × ℝ)) : TimeM ℕ ℕ :=
  match es with
  | [] => ⟨0, 1⟩
  | e :: es => do
    let best ← scanFirstEdge 1 (0, e) es
    pure best.1

/-- Normalize and rotate a boundary to its first angular edge. The additional budget covers
orientation, reversal, construction of edge differences, rotation and reading the start vertex. -/
noncomputable def prepareBoundary {n : ℕ} (p : TangentPolygon ℝ n) :
    TimeM ℕ ((ℝ × ℝ) × List (ℝ × ℝ)) := do
  TimeM.tick (20 * n + 20)
  let r := normalizedBoundary p
  let es := edgeVectors r
  let i ← firstEdgeIndex es
  pure (r.toArray[i]?.getD 0, es.rotate i)

/-- Emit the current vertex and advance along the earlier edge, adding equal-angle heads.
The budgets count angular tests, vector arithmetic, list operations and both output scalars.
Emit one vertex per step until the fuel runs out or both edge lists are empty. For complete
polygon boundaries and sufficient fuel, the final point is the starting point and is not
repeated. -/
@[expose] noncomputable def walkMergedEdges : ℕ → (ℝ × ℝ) → List (ℝ × ℝ) → List (ℝ × ℝ) →
    TimeM ℕ (List (ℝ × ℝ)) := by
  classical
  exact fun fuel z as bs => match fuel, as, bs with
    | 0, _, _ => ⟨[], 1⟩
    | _ + 1, [], [] => ⟨[], 1⟩
    | fuel + 1, a :: as, [] => do
      TimeM.tick 10
      let tail ← walkMergedEdges fuel (z + a) as []
      pure (z :: tail)
    | fuel + 1, [], b :: bs => do
      TimeM.tick 10
      let tail ← walkMergedEdges fuel (z + b) [] bs
      pure (z :: tail)
    | fuel + 1, a :: as, b :: bs => do
      TimeM.tick 50
      let next := if Earlier a b then (a, as, b :: bs)
        else if Earlier b a then (b, a :: as, bs) else (a + b, as, bs)
      let tail ← walkMergedEdges fuel (z + next.1) next.2.1 next.2.2
      pure (z :: tail)

/-- One algorithm for all input sizes. Elementary real arithmetic and comparisons, integer
index operations, array accesses and list-cell accesses/allocations have unit cost. The fixed
budgets above upper-bound these operations; no coordinate-dependent computation is supplied
as free data. Writing each output coordinate is charged. -/
noncomputable def minkowskiBoundary {n m : ℕ} (p : TangentPolygon ℝ n)
    (q : TangentPolygon ℝ m) : TimeM ℕ (List (ℝ × ℝ)) := do
  let a ← prepareBoundary p
  let b ← prepareBoundary q
  TimeM.tick 2
  walkMergedEdges (n + m) (a.1 + b.1) a.2 b.2

/-- **Minkowski sums and their linear-time polygon construction.** Pointwise addition is the
set of pairwise vector sums; its maximizers of any continuous linear functional are the sums
of the two maximizing sets, including entire supporting edges. The uniform algorithm
`minkowskiBoundary` returns the boundary of the sum of two convex polygons, with at most
`n + m` edges, by merging directed edges cyclically and adding co-directed pairs.

Inputs list the distinct extreme vertices of a nondegenerate convex polygon in either cyclic
orientation, with at least three vertices and no redundant collinear vertices. Reversal
normalizes the orientation. Costs use exact real arithmetic with the elementary operation
budgets documented above; one constant bounds the work for every input size and coordinate.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 34, “Computing the Minkowski Sum of Convex Polygons”, Observation and Claim,
pp. 200–201, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>.
-/
theorem_wanted minkowskiConvexPolygons_spec :
    (∀ (A B : Set (ℝ × ℝ)) (z : ℝ × ℝ),
      z ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z) ∧
    (∀ (A B : Set (ℝ × ℝ)) (f : (ℝ × ℝ) →L[ℝ] ℝ),
      f.toExposed (A + B) = f.toExposed A + f.toExposed B) ∧
    ∃ C : ℕ, 0 < C ∧ ∀ (n m : ℕ) (p : TangentPolygon ℝ n) (q : TangentPolygon ℝ m),
      p.IsCyclicConvex → q.IsCyclicConvex →
      ∃ (k : ℕ) (out : TangentPolygon ℝ k),
        (minkowskiBoundary p q).ret = out.toList ∧
          Counterclockwise out ∧ carrier out = carrier p + carrier q ∧
          Convex ℝ (carrier out) ∧
          Counterclockwise (normalizedBoundary p) ∧ Counterclockwise (normalizedBoundary q) ∧
          CyclicEdgeMerge (edgeVectors (normalizedBoundary p))
            (edgeVectors (normalizedBoundary q)) (edgeVectors out) ∧
          k ≤ n + m ∧ (minkowskiBoundary p q).time ≤ C * (n + m)

end Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons
