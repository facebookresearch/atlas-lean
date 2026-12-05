/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.ConvexTangents
public import MathlibExt.Analysis.Convex.ExposedAdd
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Minkowski sums of convex polygons

A supporting edge can consist entirely of maximizers of a fixed linear functional, not just
its two vertices. The identity for these maximizing sets is `ContinuousLinearMap.toExposed_add`.
For the strictly convex real polygons considered here, the boundary of the sum is specified by
merging the directed edge vectors in angular order and adding pairs on the same directed ray.
The generic predicates below also accept a field with an independent linear order; the geometric
interpretation requires compatibility with the field operations.

## Reference

* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 34, “Computing the Minkowski Sum of Convex Polygons”, pp. 200–201.
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] {n : ℕ}

/-- A cyclically convex boundary for which some `direction` is negative. When the order is
compatible with the field operations, this selects the strictly convex orientation in which the
other vertices lie to the left of each directed edge. -/
def Counterclockwise (p : TangentPolygon 𝕜 n) : Prop :=
  p.IsCyclicConvex ∧ ∃ i j : Fin n, direction p[i] p[finRotate n i] p[j] < 0

/-- The convex hull of the vertices. For a convex polygon, this is the closed region it bounds. -/
def carrier (p : TangentPolygon ℝ n) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range fun i : Fin n ↦ p[i])

/-- Successive differences of vertices, including the edge from the last vertex to the first. -/
def edgeVectors (p : TangentPolygon 𝕜 n) : List (𝕜 × 𝕜) :=
  List.ofFn fun i : Fin n ↦ p[finRotate n i] - p[i]

/-- The second coordinate is positive, or it is zero and the first is positive. For real vectors
with the usual order this selects the half of the directions starting at the positive horizontal
ray and excluding the negative horizontal ray. It is false at the zero vector. -/
def upper (v : 𝕜 × 𝕜) : Prop := 0 < v.2 ∨ v.2 = 0 ∧ 0 < v.1

/-- Put `upper` vectors first; when the two vectors have the same `upper` status, use a positive
determinant. On nonzero vectors with the usual real field and order, this compares polar angles
measured from the positive horizontal ray. With an order incompatible with the field operations,
the comparison need not be asymmetric. At zero, `Earlier a 0` holds exactly when `upper a`, and
`Earlier 0 b` is false. -/
def Earlier (a b : 𝕜 × 𝕜) : Prop :=
  (upper a ∧ ¬ upper b) ∨ ((upper a ↔ upper b) ∧ 0 < cross a b)

/-- The first vector is nonzero and the second is a positive scalar multiple of it in the supplied
order. With the usual real field and order, this means the two vectors lie on the same directed
ray. -/
def CoDirected (a b : 𝕜 × 𝕜) : Prop :=
  a ≠ 0 ∧ ∃ r : 𝕜, 0 < r ∧ b = r • a

/-- Merge two edge lists by comparing just their heads: take a head admitted by `Earlier`, or add
and consume both when `CoDirected` holds. When one input ends, copy the other. The relation does
not itself check that the whole inputs are sorted or nonzero. -/
inductive Merges : List (𝕜 × 𝕜) → List (𝕜 × 𝕜) → List (𝕜 × 𝕜) → Prop
  | leftDone (bs : List (𝕜 × 𝕜)) : Merges [] bs bs
  | rightDone (as : List (𝕜 × 𝕜)) : Merges as [] as
  | left {a b : 𝕜 × 𝕜} {as bs cs : List (𝕜 × 𝕜)}
      (h : Earlier a b) (tail : Merges as (b :: bs) cs) : Merges (a :: as) (b :: bs) (a :: cs)
  | right {a b : 𝕜 × 𝕜} {as bs cs : List (𝕜 × 𝕜)}
      (h : Earlier b a) (tail : Merges (a :: as) bs cs) : Merges (a :: as) (b :: bs) (b :: cs)
  | both {a b : 𝕜 × 𝕜} {as bs cs : List (𝕜 × 𝕜)}
      (h : CoDirected a b) (tail : Merges as bs cs) : Merges (a :: as) (b :: bs) ((a + b) :: cs)

/-- A merge emits at most one edge per input edge, even when two are combined. -/
theorem Merges.length_le {as bs cs : List (𝕜 × 𝕜)} (h : Merges as bs cs) :
    cs.length ≤ as.length + bs.length := by
  induction h <;> simp only [List.length_nil, List.length_cons] at * <;> omega

/-- Up to cyclic rotation of each input and the output, both inputs are pairwise `Earlier`, and
`Merges` relates them to the output. For nonzero real edges with the usual order, this requires
strictly increasing polar angles in each rotated input, measured from the positive horizontal
ray. -/
def CyclicEdgeMerge (as bs cs : List (𝕜 × 𝕜)) : Prop :=
  ∃ ar br cr : List (𝕜 × 𝕜),
    ar.IsRotated as ∧ br.IsRotated bs ∧ cr.IsRotated cs ∧
      ar.Pairwise Earlier ∧ br.Pairwise Earlier ∧ Merges ar br cr

/-- A cyclic edge merge has at most as many edges as both input boundaries together. -/
theorem CyclicEdgeMerge.length_le {as bs cs : List (𝕜 × 𝕜)} (h : CyclicEdgeMerge as bs cs) :
    cs.length ≤ as.length + bs.length := by
  obtain ⟨ar, br, cr, ha, hb, hc, _, _, hm⟩ := h
  simpa only [ha.perm.length_eq, hb.perm.length_eq, hc.perm.length_eq] using hm.length_le

/-- Flatten both vertex arrays into scalar inputs, in polygon order and in `(x, y)` pairs. -/
def coordinates {m : ℕ} (p : TangentPolygon ℝ n) (q : TangentPolygon ℝ m)
    (i : Fin (2 * (n + m))) : ℝ :=
  let j : Fin (n + m) := ⟨i.val / 2, by have hi := i.isLt; omega⟩
  let v : ℝ × ℝ := Fin.addCases (fun a : Fin n ↦ p[a]) (fun b : Fin m ↦ q[b]) j
  if i.val % 2 = 0 then v.1 else v.2

end Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons
