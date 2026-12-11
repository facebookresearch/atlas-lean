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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Cslib.Algorithms.Lean TimeM

/-- **Start of Jarvis's march.** On an empty list, return `(0, 0)`. Otherwise scan for the
point of least y-coordinate, breaking ties by least x-coordinate; this is $p_1$, the lowest
point, which is a vertex of the convex hull. The scan uses comparisons only. -/
noncomputable def jarvisStart : List (ℝ × ℝ) → ℝ × ℝ
  | [] => (0, 0)
  | p :: ps => ps.foldl (fun b q =>
      if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) p

/-- **One wrapping step of Jarvis's march.** Given the previous point `prev` (`none` when there
is no previous point) and the current point `curr`, discard `curr` and, when present, `prev`
from the input. If no candidates remain, return `curr`. Otherwise start with the first
candidate and replace the current best `b` by each challenger `r` for which
`direction curr r b < 0`, charging one orientation test per challenger. The cost model charges
one unit per orientation test. -/
noncomputable def jarvisNext (prev : Option (ℝ × ℝ)) (curr : ℝ × ℝ)
    (pts : List (ℝ × ℝ)) : TimeM ℕ (ℝ × ℝ) := do
  let cands := pts.filter fun q => match prev with
    | none => decide (q ≠ curr)
    | some p => decide (q ≠ curr ∧ p ≠ q)
  match cands with
  | [] => pure curr
  | best :: rest =>
    rest.foldlM (fun b r => do
      ✓
      pure (if direction curr r b < 0 then r else b)) best

/-- **The gift-wrapping loop.** Starting from $p_1$ with no previous point, each iteration
appends the next vertex selected by `jarvisNext`; the loop stops, returning the accumulated
vertices, as soon as the march returns to $p_1$. At most `fuel` wrapping steps run. -/
noncomputable def jarvisLoop (pts : List (ℝ × ℝ)) (p₁ : ℝ × ℝ) :
    Option (ℝ × ℝ) → ℝ × ℝ → List (ℝ × ℝ) → ℕ → TimeM ℕ (List (ℝ × ℝ))
  | _, _, acc, 0 => pure acc
  | prev, curr, acc, fuel + 1 => do
      let next ← jarvisNext prev curr pts
      if next = p₁ then pure acc
      else jarvisLoop pts p₁ curr next (acc ++ [next]) fuel

/-- **Jarvis's march (gift wrapping).** Set `p₁ := jarvisStart pts`. Run `jarvisLoop` with no
previous point, current point `p₁`, and accumulator `[p₁]`, stopping on return to `p₁` or when
fuel runs out. -/
noncomputable def jarvisMarch (pts : List (ℝ × ℝ)) (fuel : ℕ) :
    TimeM ℕ (List (ℝ × ℝ)) :=
  let p₁ := jarvisStart pts
  jarvisLoop pts p₁ none p₁ [p₁] fuel

/-- **Consecutive triples of a cyclic vertex list.** The triples of cyclically consecutive
entries of `l`, used to say that a closed polygonal chain turns strictly left everywhere. -/
def cyclicTriples (l : List (ℝ × ℝ)) : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  ((l.zip (l.rotate 1)).zip (l.rotate 2)).map fun ((a, b), c) => (a, b, c)

/--
**Jarvis's march (gift wrapping) is correct and runs in $O(nh)$ time.** Let `pts` list without
repetition a set of `n ≥ 3` planar points with no three collinear, and let `h` be the number of
hull vertices. With fuel `n`, Jarvis's march starts at the least point in `(y,x)` order, a hull
vertex. Its output lists exactly the `h` hull vertices once each: every cyclic triple turns
strictly left, and every input point lies on or to the left of each directed cyclic edge.
Counting orientation tests, each call to `jarvisNext` costs at most `n`, and the march costs at
most `n*h`.

Here $p_1$ is `jarvisStart pts` (ties broken by least $x$), the output is
`(jarvisMarch pts n).ret`, vertices are `planarHullVertices P`, counterclockwise order means
the output starts at $p_1$ and every cyclically consecutive pair is a hull edge with every
point of $P$ on or to its left (`0 ≤ planarTurn`), with every cyclically consecutive triple
turning strictly left (`0 < planarTurn`), and time counts orientation tests
(`direction` evaluations), one unit each.

Sources: T. M. Chan, "Optimal output-sensitive convex hull algorithms in two and three
dimensions", Discrete & Computational Geometry 16 (1996), 361–368,
https://doi.org/10.1007/BF02712873, Section 2; R. Seidel, "Convex hull computations",
Handbook of Discrete and Computational Geometry, 3rd ed. (2017), Section 26.4,
https://doi.org/10.1201/9781315119601; D. M. Mount, CMSC 754: Computational Geometry,
Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted jarvisMarch_correct (pts : List (ℝ × ℝ)) (n : ℕ)
    (hcard : pts.toFinset.card = n) (hn : 3 ≤ n) (hnd : pts.Nodup)
    (hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0) :
    let P := pts.toFinset
    let V := planarHullVertices P
    let h := V.card
    let out := (jarvisMarch pts n).ret
    jarvisStart pts ∈ V ∧
    out.head? = some (jarvisStart pts) ∧
    out.toFinset = V ∧
    out.Nodup ∧
    out.length = h ∧
    (∀ t ∈ cyclicTriples out, 0 < planarTurn t.1 t.2.1 t.2.2) ∧
    (∀ u v, (u, v) ∈ out.zip (out.rotate 1) → ∀ p ∈ P, 0 ≤ planarTurn u v p) ∧
    (∀ prev curr, (jarvisNext prev curr pts).time ≤ n) ∧
    (jarvisMarch pts n).time ≤ n * h

end Cslib.Algorithms.Lean.Geometry
