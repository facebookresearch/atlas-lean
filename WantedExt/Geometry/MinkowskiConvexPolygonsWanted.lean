/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.HalfPlaneIntersection
public import CSLibExt.Algorithms.Lean.Geometry.MinkowskiConvexPolygons

/-!
# The linear bound for the sum of two convex polygons

The statement counts the reached nodes of an algebraic computation tree and the scalar slots
of its output. It makes no claim about the size of the tree, uniform construction of the
programs, or bit complexity. The polygon label has no recession rays, so it returns just the
vertex coordinates.

## Reference

* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 34, “Computing the Minkowski Sum of Convex Polygons”, pp. 200–201.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons

/-- **Minkowski sum of two convex polygons in linear work.** The inputs are strictly convex
polygons with counterclockwise boundaries and with `n, m ≥ 3` vertices, respectively. There is one
constant `C` for all input lengths `n, m`. For each pair of lengths a tree and its output labels
are fixed before the coordinates are known. They return the vertices of the filled Minkowski sum
in counterclockwise order, with at most `n + m` vertices and supporting edges and no recession
rays. The directed edge sequence is the cyclic merge of the two input sequences, adding
co-directed pairs. The reached nodes and returned scalar slots together cost at most
`C * (n + m)`. -/
theorem_wanted exists_minkowskiConvexPolygons_linear :
    ∃ C : ℕ, ∀ n m : ℕ,
      ∃ (program : AlgebraicComputationTree.Program (2 * (n + m)) 0)
        (labels : HalfPlaneOutput.Labels (2 * (n + m)) program),
        ∀ (p : TangentPolygon ℝ n) (q : TangentPolygon ℝ m),
          Counterclockwise p → Counterclockwise q →
          ∃ (k : ℕ) (out : TangentPolygon ℝ k) (b : Bool) (steps slots : ℕ)
            (run : program.Evaluates (coordinates p q) Fin.elim0 b steps),
            HalfPlaneOutput.Returns (coordinates p q) run labels
                (.polygon (List.ofFn fun i : Fin k ↦ out[i]) []) slots ∧
              Counterclockwise out ∧ carrier out = carrier p + carrier q ∧
              CyclicEdgeMerge (edgeVectors p) (edgeVectors q) (edgeVectors out) ∧
              k ≤ n + m ∧ (HalfPlaneShape.edges (carrier out)).encard ≤ n + m ∧
              steps + slots ≤ C * (n + m)

end Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons
