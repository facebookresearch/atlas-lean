/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.TangentSearch

/-- The closed polygon determined by its vertex array. -/
def carrier (v : Array (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range fun i : Fin v.size => v[i]'i.isLt)

/-- The successor index includes the closing edge of the array. -/
def cyclicNext {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Genuine vertices in boundary order, with either traversal orientation. -/
def CyclicConvex (v : Array (ℝ × ℝ)) : Prop :=
  ConvexIndependent ℝ (fun i : Fin v.size => v[i]'i.isLt) ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ i j : Fin v.size,
        0 ≤ s * direction (v[i]'i.isLt) (v[cyclicNext i]'(cyclicNext i).isLt) (v[j]'j.isLt)

/-- The line through the query point and a contact vertex. -/
def contactLine (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin v.size) : Set (ℝ × ℝ) :=
  {x | direction p v[i] x = 0}

/-- A supporting line has the whole closed polygon on one side. -/
def Supports (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin v.size) : Prop :=
  p ≠ v[i] ∧ ((∀ x ∈ carrier v, 0 ≤ direction p v[i] x) ∨
    (∀ x ∈ carrier v, direction p v[i] x ≤ 0))

/-- Indices below `m` address vertices; index `m` addresses the external point. -/
abbrev OrientationQuery (m : Nat) := Fin (m + 1) × Fin (m + 1) × Fin (m + 1)

/-- Resolve a point index without geometric tests. -/
def queryPoint (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin (v.size + 1)) : ℝ × ℝ :=
  if h : i.val < v.size then v[i.val] else p

/-- One query evaluates the prerequisite orientation predicate once and returns its sign. -/
noncomputable def answer (v : Array (ℝ × ℝ)) (p : ℝ × ℝ)
    (q : OrientationQuery v.size) : Ordering :=
  let d := direction (queryPoint v p q.1) (queryPoint v p q.2.1) (queryPoint v p q.2.2)
  if d < 0 then .lt else if d = 0 then .eq else .gt

/-- A binary-search variant over the half-open vertex interval `[lo, hi)`.
Each round asks orientation queries and selects one midpoint half using only their answers.
Subsequent queries may depend on those answers; a singleton returns its vertex index. -/
inductive Search (m : Nat) : Nat → Nat → Type
  | leaf (lo : Nat) (hlo : lo < m) : Search m lo (lo + 1)
  | branch {lo hi : Nat} (h : lo + 1 < hi)
      (queries : List (OrientationQuery m)) (chooseLeft : List Ordering → Bool)
      (left : List Ordering → Search m lo ((lo + hi) / 2))
      (right : List Ordering → Search m ((lo + hi) / 2) hi) : Search m lo hi

/-- Execute the search, counting exactly the orientation queries on the selected path.
Array access, sign comparisons, index arithmetic and control flow are free in this model. -/
def run {m lo hi : Nat} (oracle : OrientationQuery m → Ordering)
    (search : Search m lo hi) : Fin m × Nat :=
  match search with
  | .leaf i h => (⟨i, h⟩, 0)
  | .branch _ queries chooseLeft left right =>
    let signs := queries.map oracle
    let result := if chooseLeft signs then run oracle (left signs) else run oracle (right signs)
    (result.1, queries.length + result.2)

/-- **Tangents from an external point take logarithmically many orientation tests.**
For a convex polygon in the plane with `m ≥ 3` genuine vertices in cyclic array order and
an external point, two searches return contact vertices for the two distinct supporting
lines through that point. Every supporting line through a vertex is one of these lines.
The total number of orientation tests is at most `C * (1 + Nat.log2 m)`, for a constant
independent of the polygon and query point. The search families depend only on the array
size; all geometric information enters through signs of `direction` evaluations.

Here a polygon has genuine extreme vertices (`ConvexIndependent`), rather than redundant
collinear boundary samples; either clockwise or counterclockwise order is allowed. The
external point may be collinear with an edge, and the contact vertex need not be unique.
`Search` explicitly refines the vertex interval by midpoint halving.

Sources: T. M. Chan, "Optimal output-sensitive convex hull algorithms in two and three
dimensions", Discrete & Computational Geometry 16 (1996), 361–368, Section 2,
https://doi.org/10.1007/BF02712873 (binary or Fibonacci tangent search); D. M. Mount,
CMSC 754: Computational Geometry, University of Maryland, Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf
(the two supporting lines through an external point). -/
theorem_wanted tangents_logarithmic_orientation_tests :
    ∃ C : Nat, ∃ searches : (m : Nat) → 3 ≤ m → Search m 0 m × Search m 0 m,
      ∀ (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size) (p : ℝ × ℝ),
        CyclicConvex v → p ∉ carrier v →
        let algorithms := searches v.size hm
        let first := run (answer v p) algorithms.1
        let second := run (answer v p) algorithms.2
        Supports v p first.1 ∧ Supports v p second.1 ∧
          contactLine v p first.1 ≠ contactLine v p second.1 ∧
          (∀ i : Fin v.size, Supports v p i →
            contactLine v p i = contactLine v p first.1 ∨
              contactLine v p i = contactLine v p second.1) ∧
          first.2 + second.2 ≤ C * (1 + v.size.log2)

end Cslib.Algorithms.Lean.Geometry.TangentSearch
