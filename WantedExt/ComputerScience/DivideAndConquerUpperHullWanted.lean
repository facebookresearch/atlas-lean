/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import WantedExt.ComputerScience.PlanarConvexHullWanted
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Counterclockwise orientation.** For points $p, q, r \in \mathbb{R}^2$,
$\mathrm{Orient}(p, q, r) = -\mathrm{DIRECTION}(p, q, r)$ is positive when $p, q, r$
make a counterclockwise (left) turn. -/
noncomputable def orient (p q r : ℝ × ℝ) : ℝ := -direction p q r

/-- **Upper hull chains.** `IsUpperHull ps H` says the list `H` is the upper hull chain of
the finite point set `ps`: `H` runs from the leftmost to the rightmost point of `ps` through
input points with strictly increasing $x$-coordinates, every point of `ps` lies on or below
each directed edge, turns are strict right turns, and the vertices are exactly the hull
vertices on or above the line through the endpoints. -/
def IsUpperHull (ps H : List (ℝ × ℝ)) : Prop :=
  ∃ a b : ℝ × ℝ,
    H.head? = some a ∧ H.getLast? = some b ∧
    a ∈ ps ∧ b ∈ ps ∧
    (∀ p ∈ ps, a.1 ≤ p.1 ∧ p.1 ≤ b.1) ∧
    (∀ v ∈ H, v ∈ ps) ∧
    H.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ u v, (u, v) ∈ H.zip H.tail → ∀ p ∈ ps, orient u v p ≤ 0) ∧
    (∀ (i : ℕ) (h : i + 2 < H.length), orient H[i] H[i + 1] H[i + 2] < 0) ∧
    (∀ v ∈ H, v ∈ planarHullVertices ps.toFinset) ∧
    (∀ v ∈ planarHullVertices ps.toFinset, 0 ≤ orient a b v → v ∈ H)

/-- **Brute-force upper hull.** For one or two points, given by increasing $x$-coordinate, the
upper hull is the input list at no cost. For three points, one orientation test decides whether
the middle point lies strictly above the chord through the other two. Only called on lists of
length at most three. -/
noncomputable def bruteUpperHull : List (ℝ × ℝ) → List (ℝ × ℝ) × ℕ
  | [] => ([], 0)
  | [a] => ([a], 0)
  | [a, b] => ([a, b], 0)
  | [a, b, c] => if orient a b c < 0 then ([a, b, c], 1) else ([a, c], 1)
  | _ => ([], 0)

/-- **Rightward tangent walk.** Starting from index `i` into `Hl` and index `j` into `Hr`,
advance `j` while $\mathrm{Orient}(p', p'', q'') \ge 0$ for the successor $q''$ of
$p'' = Hr[j]$, where $p' = Hl[i]$. Returns the final indices and the number of orientation
tests performed. The fuel argument bounds the number of steps. -/
noncomputable def tangentAdvance (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    match Hl[i]?, Hr[j]?, Hr[j + 1]? with
    | some p', some p'', some q'' =>
      if orient p' p'' q'' < 0 then (i, j, 1)
      else let (i', j', t) := tangentAdvance Hl Hr i (j + 1) fuel; (i', j', t + 1)
    | _, _, _ => (i, j, 0)

/-- **Leftward tangent walk.** Starting from index `i` into `Hl` and index `j` into `Hr`,
retreat `i` while $\mathrm{Orient}(p'', p', q') \le 0$ for the predecessor $q'$ of
$p' = Hl[i]$, where $p'' = Hr[j]$. Returns the final indices and the number of orientation
tests performed. The fuel argument bounds the number of steps. -/
noncomputable def tangentRetreat (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    match Hl[i]?, Hr[j]?, i with
    | some p', some p'', i' + 1 =>
      match Hl[i']? with
      | some q' =>
        if 0 < orient p'' p' q' then (i, j, 1)
        else let (i'', j', t) := tangentRetreat Hl Hr i' j fuel; (i'', j', t + 1)
      | none => (i, j, 0)
    | _, _, _ => (i, j, 0)

/-- **Upper-tangent loop.** Repeat the rightward walk and then the leftward walk until neither
index moves. Returns the tangent indices and the total number of orientation tests. The fuel
argument bounds the number of outer iterations. -/
noncomputable def upperTangentAux (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    let (i1, j1, t1) := tangentAdvance Hl Hr i j (Hr.length + 1)
    let (i2, j2, t2) := tangentRetreat Hl Hr i1 j1 (Hl.length + 1)
    if i2 = i ∧ j2 = j then (i2, j2, t1 + t2)
    else let (i3, j3, t3) := upperTangentAux Hl Hr i2 j2 fuel; (i3, j3, t1 + t2 + t3)

/-- **Upper tangent.** For the upper hull `Hl` of a left point set and the upper hull `Hr` of a
right one, run the tangent loop from the rightmost vertex of `Hl` and the leftmost vertex of
`Hr`. Returns the tangent indices and the number of orientation tests performed. -/
noncomputable def upperTangent (Hl Hr : List (ℝ × ℝ)) : ℕ × ℕ × ℕ :=
  upperTangentAux Hl Hr (Hl.length - 1) 0 (Hl.length + Hr.length + 1)

/-- **Merging upper hulls.** Keep the vertices of `Hl` up to the tangent vertex and the vertices
of `Hr` from the tangent vertex, together with the number of orientation tests used by the
tangent search. -/
noncomputable def mergeUpperHulls (Hl Hr : List (ℝ × ℝ)) : List (ℝ × ℝ) × ℕ :=
  let (i, j, t) := upperTangent Hl Hr
  (Hl.take (i + 1) ++ Hr.drop j, t)

/-- **Divide-and-conquer recursion.** On at most three points use brute force; otherwise split
the $x$-sorted input after $\lfloor n/2 \rfloor$ points, recurse on both halves, and merge the
resulting upper hulls. Returns the merged chain and the total number of orientation tests;
splitting is free in the orientation-test count (the running-time model charges it in
`dcUpperHullRecTime`). -/
noncomputable def dcUpperHullRec (ps : List (ℝ × ℝ)) : List (ℝ × ℝ) × ℕ :=
  if _h : ps.length ≤ 3 then bruteUpperHull ps
  else
    let L := ps.take (ps.length / 2)
    let R := ps.drop (ps.length / 2)
    let (Hl, tl) := dcUpperHullRec L
    let (Hr, tr) := dcUpperHullRec R
    let (H, tm) := mergeUpperHulls Hl Hr
    (H, tl + tr + tm)
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- **Divide-and-conquer upper hull.** Sort the input points by $x$-coordinate and run the
divide-and-conquer recursion. Returns the upper hull chain and the number of orientation tests
performed; sorting is free in the orientation-test count (the running-time model charges it in
`dcUpperHullTime`). -/
noncomputable def dcUpperHull (ps : List (ℝ × ℝ)) : List (ℝ × ℝ) × ℕ :=
  dcUpperHullRec (ps.mergeSort fun a b => decide (a.1 ≤ b.1))

/-- **Cost of sorting.** The running-time model charges `n * Nat.clog 2 n` units to sort `n`
points by $x$-coordinate, the comparison count of the initial $O(n \log n)$ comparison sort. -/
def sortTime (ps : List (ℝ × ℝ)) : ℕ :=
  ps.length * Nat.clog 2 ps.length

/-- **Brute-force running time.** The base case visits each of its at most three points once and
pays one unit per orientation test it performs. -/
noncomputable def bruteUpperHullTime (ps : List (ℝ × ℝ)) : ℕ :=
  ps.length + (bruteUpperHull ps).2

/-- **Merge running time.** The merge visits each vertex of the two hulls once during the tangent
walks, pays one unit per orientation test of the tangent search, and pays one unit per vertex of
the rebuilt merged chain. -/
noncomputable def mergeUpperHullsTime (Hl Hr : List (ℝ × ℝ)) : ℕ :=
  let (_, _, t) := upperTangent Hl Hr
  (Hl.length + Hr.length) + t + (mergeUpperHulls Hl Hr).1.length

/-- **Recursion running time.** Below four points, the brute-force cost. Otherwise the split
traverses all $n$ points, both halves are solved recursively, and the two hulls are merged. -/
noncomputable def dcUpperHullRecTime (ps : List (ℝ × ℝ)) : ℕ :=
  if _h : ps.length ≤ 3 then bruteUpperHullTime ps
  else
    let L := ps.take (ps.length / 2)
    let R := ps.drop (ps.length / 2)
    let (Hl, _) := dcUpperHullRec L
    let (Hr, _) := dcUpperHullRec R
    ps.length + dcUpperHullRecTime L + dcUpperHullRecTime R + mergeUpperHullsTime Hl Hr
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- **Total running time.** The initial sort by $x$-coordinate plus the recursion. -/
noncomputable def dcUpperHullTime (ps : List (ℝ × ℝ)) : ℕ :=
  sortTime ps + dcUpperHullRecTime (ps.mergeSort fun a b => decide (a.1 ≤ b.1))

/-- **Divide-and-conquer upper hull.** Let $P$ be a nonempty set of $n$ points of $\mathbb{R}^2$
with distinct $x$-coordinates and no three on a line. The divide-and-conquer algorithm sorts $P$
by $x$-coordinate, splits it into halves of sizes $\lfloor n/2 \rfloor$ and $\lceil n/2 \rceil$,
solves both halves recursively (by brute force below four points; the upper hull of one or two
points is the list of these points by increasing $x$-coordinate), and merges the two upper hulls
along their upper tangent: starting from the rightmost vertex of the left hull and the leftmost
vertex of the right hull, it repeats the two orientation walks — advancing right while
$\mathrm{Orient} \ge 0$, then retreating left while $\mathrm{Orient} \le 0$ — until neither
endpoint moves, keeping the left vertices up to the tangent and the right vertices from it. The
tangent carries all of $P$ on or below it, the merge uses a linear number of orientation tests,
and the algorithm returns the upper hull of $P$ in $O(n \log n)$ orientation tests. The
`ps ≠ []` hypothesis is the nonempty-input convention; the empty input returns `([], 0)` with
zero running time. For nonempty inputs of length at most two with strictly increasing
$x$-coordinates, the input list itself is the upper hull. The running-time model charges one
unit per orientation test and per point or hull vertex visited,
$n \cdot \lceil \log_2 n \rceil$ for the initial sort, and $n$ for each split; the recursion
satisfies $T(n) \le T(\lfloor n/2 \rfloor) + T(\lceil n/2 \rceil) + 7n$, and the algorithm takes
$O(n \log n)$ time. One pass of the two walks does not suffice in general. The lower hull is
symmetric.

Sources: D. M. Mount, CMSC 754: Computational Geometry, Spring 2020, Lecture 2, "Convex Hull
by Divide-and-Conquer" and "Computing the upper tangent",
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted divideAndConquerUpperHull :
    (∀ (L R Hl Hr : List (ℝ × ℝ)),
      (∀ p ∈ L, ∀ q ∈ R, p.1 < q.1) →
      ((L ++ R).map Prod.fst).Nodup →
      (∀ a ∈ L ++ R, ∀ b ∈ L ++ R, ∀ c ∈ L ++ R,
        a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0) →
      IsUpperHull L Hl →
      IsUpperHull R Hr →
      let (i, j, t) := upperTangent Hl Hr
      ∃ p' p'' : ℝ × ℝ,
        Hl[i]? = some p' ∧
        Hr[j]? = some p'' ∧
        (∀ q'', Hr[j + 1]? = some q'' → orient p' p'' q'' < 0) ∧
        (∀ q', 0 < i → Hl[i - 1]? = some q' → 0 < orient p'' p' q') ∧
        (∀ p ∈ L ++ R, orient p' p'' p ≤ 0) ∧
        (mergeUpperHulls Hl Hr).1 = Hl.take (i + 1) ++ Hr.drop j ∧
        IsUpperHull (L ++ R) (mergeUpperHulls Hl Hr).1 ∧
        t ≤ 4 * (Hl.length + Hr.length) ∧
        mergeUpperHullsTime Hl Hr ≤ 6 * (Hl.length + Hr.length)) ∧
    (∀ ps : List (ℝ × ℝ),
      ps ≠ [] →
      (ps.map Prod.fst).Nodup →
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0) →
      let (H, c) := dcUpperHull ps
      IsUpperHull ps H ∧ c ≤ 4 * ps.length * Nat.clog 2 ps.length + ps.length) ∧
    (dcUpperHull [] = ([], 0) ∧ dcUpperHullTime [] = 0) ∧
    (∀ ps : List (ℝ × ℝ),
      ps ≠ [] →
      ps.length ≤ 2 →
      ps.Pairwise (fun p q => p.1 < q.1) →
      IsUpperHull ps ps) ∧
    (∀ ps : List (ℝ × ℝ),
      ps.Pairwise (fun p q => p.1 < q.1) →
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0) →
      4 ≤ ps.length →
      let n := ps.length
      let L := ps.take (n / 2)
      let R := ps.drop (n / 2)
      L.length = n / 2 ∧ R.length = n - n / 2 ∧
      dcUpperHullRecTime ps ≤ dcUpperHullRecTime L + dcUpperHullRecTime R + 7 * n) ∧
    ∀ ps : List (ℝ × ℝ),
      ps ≠ [] →
      (ps.map Prod.fst).Nodup →
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0) →
      dcUpperHullTime ps ≤ 8 * ps.length * Nat.clog 2 ps.length + 8 * ps.length

end Cslib.Algorithms.Lean.Geometry
