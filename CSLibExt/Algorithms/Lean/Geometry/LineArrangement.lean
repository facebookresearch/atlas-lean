/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Arrangement of lines

A finite set of real affine lines, including vertical lines, subdivides the real plane. The
vertices are points on two distinct lines; the edges are the connected components of each line
with its vertices removed; and the faces are the connected components of the complement of the
union of all the lines. Edges do not include their endpoints, and neither edges nor faces need
be bounded. An arrangement is simple if no two distinct lines are parallel and no three
distinct lines pass through a common point. The empty arrangement has the whole plane as its
only face and no vertices or edges.

## References

* Dan Halperin and Micha Sharir, *Arrangements*, Chapter 28 of the *Handbook of Discrete and
  Computational Geometry*, 3rd ed., CRC Press, 2017, §28.1.1, glossary and "Example: An
  Arrangement of Lines".
* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 14, "Line Arrangements" and "Combinatorial Properties", pp. 86–87.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Affine line in the real plane.** A nonempty affine subspace of $\mathbb R^2$ whose direction
has real dimension one. This includes vertical lines. -/
abbrev AffineLine :=
  {ℓ : AffineSubspace ℝ (ℝ × ℝ) // (ℓ : Set (ℝ × ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1}

/-- **Arrangement of lines.** A finite set $L$ of distinct affine lines subdivides $\mathbb R^2$
into vertices (points on at least two lines of $L$), edges (maximal connected subsets of a line
of $L$ with its vertices removed), and faces (connected components of the complement of the
union of $L$). An edge can be an open segment, an open ray, or a whole line, and a face can be
unbounded. The arrangement is simple when no two distinct lines are parallel and no three
distinct lines meet at a point. The empty arrangement has no vertices or edges and has the
whole plane as its only face; arrangements with at most one line are simple.

See Dan Halperin and Micha Sharir, *Arrangements*, §28.1.1 (glossary and planar example), and
David M. Mount, *CMSC 754: Computational Geometry*, Lecture 14, pp. 86–87. -/
structure LineArrangement where
  /-- **Supporting lines.** The finite set $L$, with no minimum size. -/
  lines : Finset AffineLine

namespace LineArrangement

variable (A : LineArrangement)

/-- **Vertices of a line arrangement.** The points common to two distinct lines of $L$.
A point where three or more lines meet is still a single vertex. -/
def vertices : Set (ℝ × ℝ) :=
  {p | ∃ ℓ ∈ A.lines, ∃ m ∈ A.lines, ℓ ≠ m ∧ p ∈ ℓ.val ∧ p ∈ m.val}

/-- **Edges of a line arrangement.** The connected components of each line of $L$ with the
vertices removed. The base point must lie on the punctured line, so no empty set is an edge. -/
def edges : Set (Set (ℝ × ℝ)) :=
  {e | ∃ ℓ ∈ A.lines, ∃ p ∈ (ℓ.val : Set (ℝ × ℝ)) \ A.vertices,
    connectedComponentIn ((ℓ.val : Set (ℝ × ℝ)) \ A.vertices) p = e}

/-- **Faces of a line arrangement.** The connected components of the complement of the union of
$L$, including unbounded components. The base point lies in the complement, so no empty set is
a face. -/
def faces : Set (Set (ℝ × ℝ)) :=
  {f | ∃ p ∈ (⋃ ℓ ∈ A.lines, (ℓ.val : Set (ℝ × ℝ)))ᶜ,
    connectedComponentIn (⋃ ℓ ∈ A.lines, (ℓ.val : Set (ℝ × ℝ)))ᶜ p = f}

/-- **Simple line arrangement.** No two distinct lines of $L$ are parallel and no three
pairwise distinct lines of $L$ have a point in common. There is no lower bound on $|L|$. -/
structure IsSimple : Prop where
  /-- **No parallel pair.** Two distinct members of $L$ are never parallel. -/
  noParallel : (↑A.lines : Set AffineLine).Pairwise fun ℓ m ↦ ¬ ℓ.val.Parallel m.val
  /-- **No triple concurrence.** Three pairwise distinct members of $L$ have no common point. -/
  noTriple : ∀ ⦃ℓ m n : AffineLine⦄, ℓ ∈ A.lines → m ∈ A.lines → n ∈ A.lines →
    ℓ ≠ m → ℓ ≠ n → m ≠ n → ¬ ∃ p : ℝ × ℝ, p ∈ ℓ.val ∧ p ∈ m.val ∧ p ∈ n.val

/-- **Vertex membership.** A point is a vertex exactly when two distinct supporting lines
contain it. -/
theorem mem_vertices_iff {p : ℝ × ℝ} :
    p ∈ A.vertices ↔ ∃ ℓ ∈ A.lines, ∃ m ∈ A.lines, ℓ ≠ m ∧ p ∈ ℓ.val ∧ p ∈ m.val :=
  Iff.rfl

/-- **Edge membership.** A set is an edge exactly when it is the component of a point on a
supporting line after removing all vertices. -/
theorem mem_edges_iff {e : Set (ℝ × ℝ)} :
    e ∈ A.edges ↔ ∃ ℓ ∈ A.lines, ∃ p ∈ (ℓ.val : Set (ℝ × ℝ)) \ A.vertices,
      connectedComponentIn ((ℓ.val : Set (ℝ × ℝ)) \ A.vertices) p = e :=
  Iff.rfl

/-- **Face membership.** A set is a face exactly when it is the component of a point outside
all supporting lines. -/
theorem mem_faces_iff {f : Set (ℝ × ℝ)} :
    f ∈ A.faces ↔ ∃ p ∈ (⋃ ℓ ∈ A.lines, (ℓ.val : Set (ℝ × ℝ)))ᶜ,
      connectedComponentIn (⋃ ℓ ∈ A.lines, (ℓ.val : Set (ℝ × ℝ)))ᶜ p = f :=
  Iff.rfl

end LineArrangement

end Cslib.Algorithms.Lean.Geometry
