/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.ConvexTangents
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Minkowski sums of convex polygons

An extreme point in a *fixed direction* here means a maximizer of that linear functional,
not necessarily a vertex. In particular, a supporting edge can consist entirely of maximizers.
The boundary of the sum is specified by merging the directed edge vectors of the two polygons
in angular order, adding the two vectors when they point along the same ray.

## Reference

* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 34, “Computing the Minkowski Sum of Convex Polygons”, pp. 200–201.
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons

/-- The maximizers of a fixed linear functional on the Minkowski sum are exactly the pairwise
sums of its maximizers on the two sets. No existence of a maximizer is assumed. -/
theorem toExposed_add {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (f : E →L[ℝ] ℝ) (s t : Set E) : f.toExposed (s + t) = f.toExposed s + f.toExposed t := by
  ext z
  constructor
  · intro hz
    change z ∈ s + t ∧ ∀ w ∈ s + t, f w ≤ f z at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hz.1
    refine Set.mem_add.mpr ⟨a, ⟨ha, ?_⟩, b, ⟨hb, ?_⟩, rfl⟩
    · intro c hc
      have h := hz.2 (c + b) (Set.mem_add.mpr ⟨c, hc, b, hb, rfl⟩)
      exact le_of_add_le_add_right (by simpa only [map_add] using h)
    · intro d hd
      have h := hz.2 (a + d) (Set.mem_add.mpr ⟨a, ha, d, hd, rfl⟩)
      exact le_of_add_le_add_left (by simpa only [map_add] using h)
  · rintro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hz
    change a ∈ s ∧ ∀ c ∈ s, f c ≤ f a at ha
    change b ∈ t ∧ ∀ d ∈ t, f d ≤ f b at hb
    refine ⟨Set.mem_add.mpr ⟨a, ha.1, b, hb.1, rfl⟩, ?_⟩
    intro w hw
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_add.mp hw
    simpa only [map_add] using add_le_add (ha.2 c hc) (hb.2 d hd)

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] {n : ℕ}

/-- A strictly convex cyclic boundary, oriented so that the other vertices lie to the left.
One negative `direction` suffices to choose the counterclockwise alternative in `IsCyclicConvex`. -/
def Counterclockwise (p : TangentPolygon 𝕜 n) : Prop :=
  p.IsCyclicConvex ∧ ∃ i j : Fin n, direction p[i] p[finRotate n i] p[j] < 0

/-- The closed polygon as a point set, including its boundary and its interior. -/
def carrier (p : TangentPolygon ℝ n) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range fun i : Fin n ↦ p[i])

/-- Successive differences of vertices, including the edge from the last vertex to the first. -/
def edgeVectors (p : TangentPolygon 𝕜 n) : List (𝕜 × 𝕜) :=
  List.ofFn fun i : Fin n ↦ p[finRotate n i] - p[i]

/-- The half of the circle that starts at the positive horizontal ray and excludes the negative
horizontal ray. This predicate is only used to order nonzero edge vectors. -/
def upper (v : 𝕜 × 𝕜) : Prop := 0 < v.2 ∨ v.2 = 0 ∧ 0 < v.1

/-- Strict polar angle order on nonzero vectors, starting at the positive horizontal ray.
Within each half of the circle the sign of the determinant compares the two angles. -/
def Earlier (a b : 𝕜 × 𝕜) : Prop :=
  (upper a ∧ ¬ upper b) ∨ ((upper a ↔ upper b) ∧ 0 < cross a b)

/-- Two nonzero edges are co-directed when the second is a positive multiple of the first. -/
def CoDirected (a b : 𝕜 × 𝕜) : Prop :=
  a ≠ 0 ∧ ∃ r : 𝕜, 0 < r ∧ b = r • a

/-- A merge of angularly sorted, nonzero edges: take the earlier head, or add and consume both
heads when their directed angles agree. When one input ends, copy the other input. -/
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

/-- Rotate the boundary lists to the common angular cut, merge them there, and allow an arbitrary
starting vertex in the cyclic output. Each input has at most one edge of any directed angle. -/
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
