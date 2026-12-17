/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Upper hull chains.** `IsUpperHull ps H` says the list `H` is the upper hull chain of
the finite point set `ps`: `H` runs from the leftmost to the rightmost point of `ps` through
input points with strictly increasing $x$-coordinates, every point of `ps` lies on or below the
line through each edge, turns are strict right turns, its vertices are hull vertices, and every
hull vertex on or above the line through the endpoints is one of them. -/
def IsUpperHull (ps H : List (ℝ × ℝ)) : Prop :=
  ∃ a b : ℝ × ℝ,
    H.head? = some a ∧ H.getLast? = some b ∧
    a ∈ ps ∧ b ∈ ps ∧
    (∀ p ∈ ps, a.1 ≤ p.1 ∧ p.1 ≤ b.1) ∧
    (∀ v ∈ H, v ∈ ps) ∧
    H.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ u v, (u, v) ∈ H.zip H.tail → ∀ p ∈ ps, planarTurn u v p ≤ 0) ∧
    (∀ (i : ℕ) (h : i + 2 < H.length), planarTurn H[i] H[i + 1] H[i + 2] < 0) ∧
    (∀ v ∈ H, v ∈ planarHullVertices ps.toFinset) ∧
    (∀ v ∈ planarHullVertices ps.toFinset, 0 ≤ planarTurn a b v → v ∈ H)

/-- **Brute-force upper hull.** Returns a list and a count of orientation tests. The empty list
and lists of one or two points are returned unchanged, with count $0$. For three points
$a, b, c$, in this order, it performs one orientation test and returns $[a, b, c]$ if
`planarTurn a b c < 0` (for $x$-sorted input: if $b$ lies strictly above the chord $ac$) and
$[a, c]$ otherwise, with count $1$. Lists of four or more points return the empty list with
count $0$; the recursion calls it only on at most three points. -/
noncomputable def bruteUpperHull : List (ℝ × ℝ) → List (ℝ × ℝ) × ℕ
  | [] => ([], 0)
  | [a] => ([a], 0)
  | [a, b] => ([a, b], 0)
  | [a, b, c] => if planarTurn a b c < 0 then ([a, b, c], 1) else ([a, c], 1)
  | _ => ([], 0)

/-- **Rightward tangent walk.** Starting from index `i` into `Hl` and index `j` into `Hr`,
advance `j` while `planarTurn p' p'' q'' ≥ 0` for the successor $q''$ of $p'' = Hr[j]$, where
$p' = Hl[i]$. Returns the final indices and the number of orientation tests performed. The fuel
argument bounds the number of steps. -/
noncomputable def tangentAdvance (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    match Hl[i]?, Hr[j]?, Hr[j + 1]? with
    | some p', some p'', some q'' =>
      if planarTurn p' p'' q'' < 0 then (i, j, 1)
      else let (i', j', t) := tangentAdvance Hl Hr i (j + 1) fuel; (i', j', t + 1)
    | _, _, _ => (i, j, 0)

/-- **Leftward tangent walk.** Starting from index `i` into `Hl` and index `j` into `Hr`,
retreat `i` while `planarTurn p'' p' q' ≤ 0` for the predecessor $q'$ of $p' = Hl[i]$, where
$p'' = Hr[j]$. Returns the final indices and the number of orientation tests performed. The fuel
argument bounds the number of steps. -/
noncomputable def tangentRetreat (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    match Hl[i]?, Hr[j]?, i with
    | some p', some p'', i' + 1 =>
      match Hl[i']? with
      | some q' =>
        if 0 < planarTurn p'' p' q' then (i, j, 1)
        else let (i'', j', t) := tangentRetreat Hl Hr i' j fuel; (i'', j', t + 1)
      | none => (i, j, 0)
    | _, _, _ => (i, j, 0)

/-- **Upper-tangent loop.** With no fuel left, return the indices `i` and `j` unchanged and the
count $0$. Otherwise run the rightward walk from `i` and `j` (with fuel `Hr.length + 1`) and then
the leftward walk (with fuel `Hl.length + 1`); stop if neither index moved, and otherwise repeat
from the new indices with one less fuel. Returns the final indices and the total number of
orientation tests. From arbitrary start indices, or with too little fuel, the final indices need
not give an upper tangent; `divideAndConquerUpperHull` states the tangent property only for upper
hull chains of $x$-separated point sets with distinct $x$-coordinates and no three points on a
line, from the start indices and fuel that `upperTangent` uses. -/
noncomputable def upperTangentAux (Hl Hr : List (ℝ × ℝ)) (i j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (i, j, 0)
  | fuel + 1 =>
    let (i1, j1, t1) := tangentAdvance Hl Hr i j (Hr.length + 1)
    let (i2, j2, t2) := tangentRetreat Hl Hr i1 j1 (Hl.length + 1)
    if i2 = i ∧ j2 = j then (i2, j2, t1 + t2)
    else let (i3, j3, t3) := upperTangentAux Hl Hr i2 j2 fuel; (i3, j3, t1 + t2 + t3)

/-- **Upper tangent.** Run the tangent loop on `Hl` and `Hr` from the last index of `Hl` and
index $0$ of `Hr`, with fuel `Hl.length + Hr.length + 1`. For upper hull chains `Hl` of a left
point set and `Hr` of a right one, these indices are the rightmost vertex of `Hl` and the leftmost
vertex of `Hr`. Returns the final indices and the number of orientation tests performed. -/
noncomputable def upperTangent (Hl Hr : List (ℝ × ℝ)) : ℕ × ℕ × ℕ :=
  upperTangentAux Hl Hr (Hl.length - 1) 0 (Hl.length + Hr.length + 1)

/-- **Merging upper hulls.** With `(i, j, t) := upperTangent Hl Hr`, return the vertices of `Hl`
up to index `i` followed by the vertices of `Hr` from index `j`, that is
`Hl.take (i + 1) ++ Hr.drop j`, together with `t`, the number of orientation tests of the tangent
search. -/
noncomputable def mergeUpperHulls (Hl Hr : List (ℝ × ℝ)) : List (ℝ × ℝ) × ℕ :=
  let (i, j, t) := upperTangent Hl Hr
  (Hl.take (i + 1) ++ Hr.drop j, t)

/-- **Divide-and-conquer recursion.** On at most three points use brute force; otherwise split
the input after its first $\lfloor n/2 \rfloor$ points, recurse on both halves, and merge the two
returned chains. Returns the merged chain and the total number of orientation tests; splitting is
free in the orientation-test count (the running-time model charges it in `dcUpperHullRecTime`).
`dcUpperHull` calls it on the input sorted by $x$-coordinate. -/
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

/-- **Divide-and-conquer upper-hull algorithm.** Sort the input points by $x$-coordinate and
return the result of `dcUpperHullRec` on the sorted list: a chain and the number of orientation
tests performed; sorting is free in the orientation-test count (the running-time model charges
it in `dcUpperHullTime`). `divideAndConquerUpperHull` states that the chain is an upper hull chain
of the input only for a nonempty input with distinct $x$-coordinates and no three points on a
line. -/
noncomputable def dcUpperHull (ps : List (ℝ × ℝ)) : List (ℝ × ℝ) × ℕ :=
  dcUpperHullRec (ps.mergeSort fun a b => decide (a.1 ≤ b.1))

/-- **Cost of sorting.** The running-time model charges `n * Nat.clog 2 n` units, that is
$n \lceil \log_2 n \rceil$, to sort `n` points by $x$-coordinate. This is the model's sorting
charge, not an exact comparison count. -/
def sortTime (ps : List (ℝ × ℝ)) : ℕ :=
  ps.length * Nat.clog 2 ps.length

/-- **Brute-force running time.** The base case pays one unit per point and one unit per
orientation test it performs. -/
noncomputable def bruteUpperHullTime (ps : List (ℝ × ℝ)) : ℕ :=
  ps.length + (bruteUpperHull ps).2

/-- **Merge running time.** With `t` the number of orientation tests of the tangent search, the
model charges `Hl.length + Hr.length + t` plus the length of the merged chain: one unit per vertex
of the two hulls, one unit per orientation test and one unit per vertex of the rebuilt merged
chain. -/
noncomputable def mergeUpperHullsTime (Hl Hr : List (ℝ × ℝ)) : ℕ :=
  let (_, _, t) := upperTangent Hl Hr
  (Hl.length + Hr.length) + t + (mergeUpperHulls Hl Hr).1.length

/-- **Recursion running time.** On at most three points, the brute-force running time.
Otherwise $n$ for the split, plus the recursion running times of the two halves, plus the merge
running time of the two chains that `dcUpperHullRec` returns for them. -/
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

/-- **Total running time.** The cost of sorting plus the recursion running time of the list
sorted by $x$-coordinate. -/
noncomputable def dcUpperHullTime (ps : List (ℝ × ℝ)) : ℕ :=
  sortTime ps + dcUpperHullRecTime (ps.mergeSort fun a b => decide (a.1 ≤ b.1))

/-- **Divide-and-conquer upper hull.** Write $\mathrm{Orient}(p, q, r)$ for twice the signed area
of the triangle $p, q, r$, positive when $p, q, r$ make a counterclockwise (left) turn. The
running-time model charges one unit per orientation test and per point or hull vertex visited,
$n \lceil \log_2 n \rceil$ for the initial sort of $n$ points, and $n$ for each split.

(1) Let $L$ and $R$ be lists of points of $\mathbb{R}^2$, every $x$-coordinate in $L$ smaller than
every $x$-coordinate in $R$, with distinct $x$-coordinates and no three of their points on a
line, and let $H_l$ and $H_r$ be upper hull chains of $L$ and $R$. The upper-tangent search starts
from the rightmost vertex $p'$ of $H_l$ and the leftmost vertex $p''$ of $H_r$ and repeats, until
neither moves, the two walks: advance $p''$ while $\mathrm{Orient}(p', p'', q'') \ge 0$ for its
successor $q''$, then retreat $p'$ while $\mathrm{Orient}(p'', p', q') \le 0$ for its
predecessor $q'$. The final $p'$ and $p''$ satisfy $\mathrm{Orient}(p', p'', q'') < 0$ for the
successor $q''$ of $p''$ and $\mathrm{Orient}(p'', p', q') > 0$ for the predecessor $q'$ of $p'$,
whenever these exist; every point of $L$ and $R$ lies on or below the line $p'p''$; the vertices
of $H_l$ up to $p'$ followed by the vertices of $H_r$ from $p''$ form an upper hull chain of $L$
and $R$ together; the search uses at most $4(|H_l| + |H_r|)$ orientation tests and the merge
takes at most $6(|H_l| + |H_r|)$ time.

(2) Let $P$ be a nonempty list of $n$ points of $\mathbb{R}^2$ with distinct $x$-coordinates and no
three on a line. The algorithm sorts $P$ by $x$-coordinate; on at most three points it uses brute
force, otherwise it splits after the first $\lfloor n/2 \rfloor$ points, recurses on both halves
and merges the two chains as in (1). It returns an upper hull chain of $P$ using at most
$4 n \lceil \log_2 n \rceil + n$ orientation tests, and its running time is at most
$8 n \lceil \log_2 n \rceil + 8 n$.

(3) On the empty input it returns the empty chain with no orientation test, in running time $0$.

(4) A nonempty list of at most two points with strictly increasing $x$-coordinates is an upper
hull chain of itself.

(5) For a list of $n \ge 4$ points with strictly increasing $x$-coordinates and no three on a
line, the two halves have $\lfloor n/2 \rfloor$ and $n - \lfloor n/2 \rfloor$ points, and the
running time of the recursion on the list is at most the sum of its running times on the two
halves plus $7n$.

Sources: D. M. Mount, CMSC 754: Computational Geometry, Spring 2020, Lecture 2, "Convex Hull
by Divide-and-Conquer" and "Computing the upper tangent",
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. The source
does not prove the explicit bounds in (1), (2) and (5), which are for the running-time model
above, nor (3) and (4). -/
theorem_wanted divideAndConquerUpperHull :
    (∀ (L R Hl Hr : List (ℝ × ℝ)),
      (∀ p ∈ L, ∀ q ∈ R, p.1 < q.1) →
      ((L ++ R).map Prod.fst).Nodup →
      (∀ a ∈ L ++ R, ∀ b ∈ L ++ R, ∀ c ∈ L ++ R,
        a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) →
      IsUpperHull L Hl →
      IsUpperHull R Hr →
      let (i, j, t) := upperTangent Hl Hr
      ∃ p' p'' : ℝ × ℝ,
        Hl[i]? = some p' ∧
        Hr[j]? = some p'' ∧
        (∀ q'', Hr[j + 1]? = some q'' → planarTurn p' p'' q'' < 0) ∧
        (∀ q', 0 < i → Hl[i - 1]? = some q' → 0 < planarTurn p'' p' q') ∧
        (∀ p ∈ L ++ R, planarTurn p' p'' p ≤ 0) ∧
        (mergeUpperHulls Hl Hr).1 = Hl.take (i + 1) ++ Hr.drop j ∧
        IsUpperHull (L ++ R) (mergeUpperHulls Hl Hr).1 ∧
        t ≤ 4 * (Hl.length + Hr.length) ∧
        mergeUpperHullsTime Hl Hr ≤ 6 * (Hl.length + Hr.length)) ∧
    (∀ ps : List (ℝ × ℝ),
      ps ≠ [] →
      (ps.map Prod.fst).Nodup →
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) →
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
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) →
      4 ≤ ps.length →
      let n := ps.length
      let L := ps.take (n / 2)
      let R := ps.drop (n / 2)
      L.length = n / 2 ∧ R.length = n - n / 2 ∧
      dcUpperHullRecTime ps ≤ dcUpperHullRecTime L + dcUpperHullRecTime R + 7 * n) ∧
    ∀ ps : List (ℝ × ℝ),
      ps ≠ [] →
      (ps.map Prod.fst).Nodup →
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) →
      dcUpperHullTime ps ≤ 8 * ps.length * Nat.clog 2 ps.length + 8 * ps.length

end Cslib.Algorithms.Lean.Geometry
