/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.PlanarConvexHullWanted
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

/-- Index of the first point attaining the least `x`-coordinate of a hull cycle. -/
noncomputable def leastXIdx (cyc : List (ℝ × ℝ)) : ℕ := by
  classical
  exact
    let x0 : ℝ := ((cyc.map Prod.fst).min?).getD 0
    cyc.findIdx (fun p => decide (p.1 = x0))

/-- Rotate a cyclic hull listing left so it starts at its least-`x` point. -/
noncomputable def rotateToLeastX (cyc : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  cyc.rotate (leastXIdx cyc)

/-- Post-processing of a hull cycle: rotate to the least-`x` vertex, project to `x`. -/
noncomputable def hullOutputToSorted (cyc : List (ℝ × ℝ)) : List ℝ :=
  (rotateToLeastX cyc).map Prod.fst

/-- Sorting by convex hull: lift the input to the parabola, run the hull algorithm,
rotate its cyclic output to the least-`x` vertex and project to `x`-coordinates.

Cost model: one unit per list element per linear pass. Lifting scans the input once;
locating the minimum scans the cycle twice (project then locate); rotation and
projection scan it a constant number of further times, for `8 * xs.length` units
beyond the hull call itself. -/
noncomputable def sortViaHull (hullAlg : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ)))
    (xs : List ℝ) : TimeM ℕ (List ℝ) :=
  let pts := xs.map fun x => (x, x ^ 2)
  let res := hullAlg pts
  ⟨hullOutputToSorted res.ret, res.time + 8 * xs.length⟩

/-- A valid hull-algorithm output for vertices `V` with hull `K`: a duplicate-free
counterclockwise vertex cycle covering `V`. Each consecutive edge and the closing
edge (reached by folding the head back under the tail) keeps `K` on its left,
matching the `planarConvexHull` boundary specification. -/
def IsHullCycle (V : Finset (ℝ × ℝ)) (K : Set (ℝ × ℝ)) (cyc : List (ℝ × ℝ)) : Prop :=
  cyc.Nodup ∧ cyc.toFinset = V ∧
  ∀ u v, (u, v) ∈ cyc.zip (cyc.tail ++ cyc.head?.toList) →
    ∀ p ∈ K, 0 ≤ planarTurn u v p

open Classical in
/-- **Sorting reduces to the planar convex hull problem.** Let `xs` list `n ≥ 3`
distinct real numbers and let `pts` lift each `x` to `(x, x ^ 2)` on the parabola.
Every lifted point is a vertex of the convex hull `K` of the lifted set. Every
counterclockwise vertex cycle starting at the least-`x` vertex lists the points in
strictly increasing `x`, hence projects to the sorted input; such a listing exists.
Consequently a hull algorithm meeting the `planarConvexHull` specification in time
`T(n)` yields, via the explicit post-processing `sortViaHull` (least-`x` rotation
plus projection), a sorting algorithm running in time `T(n) + 8 * n`.

Sources: D. G. Kirkpatrick and R. Seidel, "The ultimate planar convex hull
algorithm?", SIAM Journal on Computing 15(1) (1986), 287–299, §1 (Shamos's
observation), https://doi.org/10.1137/0215021; D. M. Mount, CMSC 754:
Computational Geometry, Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted sortingReducesToPlanarConvexHull (xs : List ℝ) (n : ℕ)
    (hcard : xs.toFinset.card = n) (hn : 3 ≤ n)
    (hnodup : xs.Nodup) :
    let pts := xs.map fun x => (x, x ^ 2)
    let P := pts.toFinset
    let V := planarHullVertices P
    let K := convexHull ℝ (↑P : Set (ℝ × ℝ))
    let sorted := xs.mergeSort (· ≤ ·)
    V = P ∧
    (∀ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V → (∀ p ∈ V, a.1 ≤ p.1) →
      out.head? = some a → IsHullCycle V K out →
      out.Pairwise (fun p q => p.1 < q.1) ∧ out.map Prod.fst = sorted) ∧
    (∃ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V ∧ (∀ p ∈ V, a.1 ≤ p.1) ∧
      out.head? = some a ∧ IsHullCycle V K out ∧ out.length = n) ∧
    ∀ (hullAlg : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))) (T : ℕ → ℕ),
      IsHullCycle V K (hullAlg pts).ret → (hullAlg pts).time ≤ T n →
      let s := sortViaHull hullAlg xs
      s.ret = sorted ∧ s.time ≤ T n + 8 * n

end Cslib.Algorithms.Lean.Geometry
