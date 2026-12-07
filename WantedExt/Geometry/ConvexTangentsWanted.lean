/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.ConvexTangents
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log

/-!
# Logarithmic orientation-test bound for tangents to a convex polygon

The complexity counts orientation queries made by a fixed `FreeM` program for a particular
polygon size, not the cost of constructing or storing the program.

## References

* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 3, p. 17, lemma on the two supporting lines through an external point.
* T. M. Chan, *Optimal output-sensitive convex hull algorithms in two and three dimensions*,
  Discrete & Computational Geometry 16 (1996), 361–368, §2,
  <https://doi.org/10.1007/BF02712873>.
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

open Cslib (FreeM)

/-- **Logarithmic tangent search.** For each vertex count $n \ge 3$, there is one orientation
query program that works for every cyclic array of $n$ extreme vertices of a convex polygon
and every external query point. The two returned indices specify distinct supporting lines
through the query. The program makes at most $C(1 + \lceil\log_2 n\rceil)$ queries on its
executed branch, with $C$ independent of $n$ and the coordinates. The polygon and exterior
hypotheses are promises on the input, not conditions the program must check. -/
theorem_wanted exists_logarithmic_tangent_tree :
    ∃ C : Nat, ∀ n : Nat, 3 ≤ n →
      ∃ search : FreeM (TangentQuery n) (Option (Fin n × Fin n)),
        ∀ (a : TangentPolygon ℝ n) (p : ℝ × ℝ),
          a.IsCyclicConvex → a.IsExterior p →
          (∃ i j, search.eval (tangentOracle a p) = some (i, j) ∧ a.IsAnswer p i j) ∧
          search.countQueries (tangentOracle a p) ≤ C * (1 + Nat.clog 2 n)

end Cslib.Algorithms.Lean.Geometry
