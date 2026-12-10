/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Lex

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

/-- Twice the signed area of the triangle; positive means a counterclockwise turn. -/
def planarTurn (a b c : ℝ × ℝ) : ℝ :=
  Matrix.det !![b.1 - a.1, b.2 - a.2; c.1 - a.1, c.2 - a.2]

/-- The points traced by the consecutive closed segments of a chain. -/
def hullChainTrace (chain : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ u v, (u, v) ∈ chain.zip chain.tail ∧ p ∈ segment ℝ u v}

/-- The input points that are not convex combinations of the other input points. -/
noncomputable def planarHullVertices (P : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) := by
  classical
  exact P.filter fun p => p ∉ convexHull ℝ (↑(P.erase p) : Set (ℝ × ℝ))

open Classical in
/-- **Convex hull of a finite planar point set.** A list of coordinate pairs represents
its underlying finite set, whose cardinality is `n ≥ 3`; the points are not all on one line.
Its convex hull is the set of convex combinations and is a convex polygon. Its `h` vertices
are exactly the input points outside the convex hull of the remaining points. A solution to
the planar convex hull problem lists these vertices once in counterclockwise boundary order,
so it excludes boundary points that are not vertices.

The lexicographic minimum `a` and maximum `b` compare x first and break ties by y. The upper
chain runs clockwise from `a` to `b` above or on the segment `ab`, and the lower chain runs
counterclockwise from `a` to `b` below or on it. They cover the boundary and meet only at their
endpoints. A left vertical edge belongs to the upper chain, a right vertical edge to the lower.
If vertex x coordinates are distinct, `a` and `b` are uniquely leftmost and rightmost.
Counterclockwise edges have the convex hull on their left; clockwise edges have it on their
right. The polygon boundary is the union of its closed edges.

Sources: D. G. Kirkpatrick and R. Seidel, “The ultimate planar convex hull algorithm?”,
SIAM Journal on Computing 15(1) (1986), 287–299, §§1–2,
https://doi.org/10.1137/0215021; R. Seidel, “Convex hull computations”, Handbook of Discrete
and Computational Geometry, 3rd ed. (2017), Chapter 26, introduction,
https://doi.org/10.1201/9781315119601; D. M. Mount, CMSC 754: Computational Geometry,
Spring 2020, Lecture 2,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted planarConvexHull (pts : List (ℝ × ℝ)) (n : ℕ)
    (hcard : pts.toFinset.card = n) (hn : 3 ≤ n)
    (hncol : ¬ Collinear ℝ (↑pts.toFinset : Set (ℝ × ℝ))) :
    let P := pts.toFinset
    let K := convexHull ℝ (↑P : Set (ℝ × ℝ))
    let V := planarHullVertices P
    let h := V.card
    ∃ (poly : Polygon (ℝ × ℝ) h) (out lower upper : List (ℝ × ℝ)) (a b : ℝ × ℝ),
      Convex ℝ K ∧
      (∀ p, p ∈ K ↔ ∃ w : (ℝ × ℝ) → ℝ,
        (∀ q ∈ P, 0 ≤ w q) ∧ ∑ q ∈ P, w q = 1 ∧ ∑ q ∈ P, w q • q = p) ∧
      K = convexHull ℝ (↑V : Set (ℝ × ℝ)) ∧
      (↑V : Set (ℝ × ℝ)) = K.extremePoints ℝ ∧
      3 ≤ h ∧
      out = List.ofFn poly.vertices ∧ out.Nodup ∧ out.toFinset = V ∧ out.length = h ∧
      poly.boundary ℝ = frontier K ∧
      (∀ i, 0 < planarTurn (poly i) (poly (finRotate h i))
        (poly (finRotate h (finRotate h i)))) ∧
      (∀ i p, p ∈ K → 0 ≤ planarTurn (poly i) (poly (finRotate h i)) p) ∧
      a ∈ V ∧ b ∈ V ∧ a.1 < b.1 ∧
      (∀ p ∈ V, toLex a ≤ toLex p ∧ toLex p ≤ toLex b) ∧
      lower.head? = some a ∧ lower.getLast? = some b ∧
      upper.head? = some a ∧ upper.getLast? = some b ∧
      lower.Pairwise (fun p q => toLex p < toLex q) ∧
      upper.Pairwise (fun p q => toLex p < toLex q) ∧
      out = lower ++ upper.reverse.tail.dropLast ∧
      frontier K = hullChainTrace upper ∪ hullChainTrace lower ∧
      hullChainTrace upper ∩ hullChainTrace lower = {a, b} ∧
      (∀ u v, (u, v) ∈ lower.zip lower.tail →
        ∀ p ∈ K, 0 ≤ planarTurn u v p) ∧
      (∀ u v, (u, v) ∈ upper.zip upper.tail →
        ∀ p ∈ K, planarTurn u v p ≤ 0) ∧
      (∀ p ∈ hullChainTrace upper, 0 ≤ planarTurn a b p) ∧
      (∀ p ∈ hullChainTrace lower, planarTurn a b p ≤ 0) ∧
      (∀ i, let u := poly i; let v := poly (finRotate h i)
        u.1 = v.1 →
          (u.1 = a.1 ∧ (v, u) ∈ upper.zip upper.tail) ∨
          (u.1 = b.1 ∧ (u, v) ∈ lower.zip lower.tail)) ∧
      ((∀ p ∈ V, ∀ q ∈ V, p.1 = q.1 → p = q) →
        ∀ p ∈ V, (p ≠ a → a.1 < p.1) ∧ (p ≠ b → p.1 < b.1))

end Cslib.Algorithms.Lean.Geometry
