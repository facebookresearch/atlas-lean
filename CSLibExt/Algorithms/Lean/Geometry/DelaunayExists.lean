/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.Lemmas

/-!
# Delaunay triangulations of planar point sets in general position

A finite set `P` of points in the plane, not all on one line, with no three distinct points
collinear and no four distinct points cocircular, has a triangulation in which the open
circumdisk of every triangle contains no point of `P`.

The triangulation consists of the triangles with vertices in `P` whose open circumdisk contains
no point of `P`, each listed once with its vertices in lexicographic order. Write `o` and `ρ` for
the circumcenter and the squared circumradius of such a triangle. Since its open circumdisk is
empty, `ρ ≤ |p - o|²` for every `p` in `P`; since no four points of `P` are cocircular, equality
holds exactly at the three vertices. For two such triangles, the difference of the functions
`u ↦ |u - o|² - ρ` is affine. It is nonnegative at the vertices of one triangle and nonpositive
at the vertices of the other, so the two triangles meet in the convex hull of their common
vertices.

To cover the convex hull of `P`, take a point `x` on no segment between points of `P`. Among the
triangles with vertices in `P` that contain `x`, choose one that minimizes `ρ - |x - o|²`, the
height at `x` of the plane through the vertices lifted to the paraboloid `z = u₁² + u₂²`,
measured from the paraboloid. If a point of `P` lay inside its circumcircle, replacing a vertex
by that point would give a triangle containing `x` with a smaller value, so the minimizer has an
empty open circumdisk. Such points `x` are dense in the convex hull, and the union of the closed
triangles is closed, so the triangles cover the whole hull.

## Main statements

* `exists_isTriangulation_and_isDelaunay`: the statement for a finite set of points, with no
  lower bound on their number.
* `exists_delaunayTriangulation`: the statement for the points of a list, at least three of
  them.

## References

* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 12, p. 75; Lecture 13,
  p. 80)][mount2020cmsc754]
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

@[expose] public section

/-- A point `p` lies strictly inside the circumcircle of the triangle `a b c`: there is a
circle through `a`, `b` and `c` that contains `p` in its interior. Stated with squared
Euclidean distances so no metric-space structure is needed. -/
def inCircumcircleInterior (a b c p : ℝ × ℝ) : Prop :=
  ∃ o : ℝ × ℝ, ∃ r : ℝ, 0 < r ∧
    (o.1 - a.1) ^ 2 + (o.2 - a.2) ^ 2 = r ^ 2 ∧
    (o.1 - b.1) ^ 2 + (o.2 - b.2) ^ 2 = r ^ 2 ∧
    (o.1 - c.1) ^ 2 + (o.2 - c.2) ^ 2 = r ^ 2 ∧
    (o.1 - p.1) ^ 2 + (o.2 - p.2) ^ 2 < r ^ 2

/-- Four points are cocircular: they lie on a common circle of positive radius. Stated
with squared Euclidean distances, in the style of `inCircumcircleInterior`. -/
def cocircular (a b c d : ℝ × ℝ) : Prop :=
  ∃ o : ℝ × ℝ, ∃ r : ℝ, 0 < r ∧
    (o.1 - a.1) ^ 2 + (o.2 - a.2) ^ 2 = r ^ 2 ∧
    (o.1 - b.1) ^ 2 + (o.2 - b.2) ^ 2 = r ^ 2 ∧
    (o.1 - c.1) ^ 2 + (o.2 - c.2) ^ 2 = r ^ 2 ∧
    (o.1 - d.1) ^ 2 + (o.2 - d.2) ^ 2 = r ^ 2

/-- The filled triangle spanned by three points. -/
def filledTriangle (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {a, b, c}

/-- `(u, v)` is an unordered edge of the triangle with vertices `a`, `b` and `c`. -/
def isTriangleEdge (a b c u v : ℝ × ℝ) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨
    (u = c ∧ v = b) ∨ (u = c ∧ v = a) ∨ (u = a ∧ v = c)

/-- A triangulation of a finite planar point set `P` is a finite set of triples whose
vertices belong to `P` and include every point of `P`. Each triple has three distinct
vertices and nonzero signed area. The filled triangles cover exactly the convex hull of
`P` and have pairwise disjoint interiors. Two distinct filled triangles are disjoint or
meet in exactly a common vertex or a full common edge. A point of `P` in a filled
triangle must be one of its vertices; a point of `P` on an edge must be an endpoint. -/
def isTriangulation (P : Finset (ℝ × ℝ))
    (tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  (∀ t ∈ tris, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P) ∧
  (∀ p ∈ P, ∃ t ∈ tris, p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ∧
  (∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    planarTurn t.1 t.2.1 t.2.2 ≠ 0) ∧
  (∀ p, p ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)) ↔
    ∃ t ∈ tris, p ∈ filledTriangle t.1 t.2.1 t.2.2) ∧
  (∀ t1 ∈ tris, ∀ t2 ∈ tris, t1 ≠ t2 →
    Disjoint (interior (filledTriangle t1.1 t1.2.1 t1.2.2))
      (interior (filledTriangle t2.1 t2.2.1 t2.2.2))) ∧
  (∀ t ∈ tris, ∀ p ∈ P, p ∈ filledTriangle t.1 t.2.1 t.2.2 →
    p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ∧
  (∀ t1 ∈ tris, ∀ t2 ∈ tris, t1 ≠ t2 →
    let F1 := filledTriangle t1.1 t1.2.1 t1.2.2
    let F2 := filledTriangle t2.1 t2.2.1 t2.2.2
    Disjoint F1 F2 ∨
      (∃ v, F1 ∩ F2 = {v} ∧
        (v = t1.1 ∨ v = t1.2.1 ∨ v = t1.2.2) ∧
        (v = t2.1 ∨ v = t2.2.1 ∨ v = t2.2.2)) ∨
      (∃ u v, isTriangleEdge t1.1 t1.2.1 t1.2.2 u v ∧
        isTriangleEdge t2.1 t2.2.1 t2.2.2 u v ∧ F1 ∩ F2 = segment ℝ u v)) ∧
  (∀ t ∈ tris, ∀ u v, isTriangleEdge t.1 t.2.1 t.2.2 u v →
    ∀ p ∈ P, p ∈ segment ℝ u v → p = u ∨ p = v)

/-- The Delaunay empty-circle property: for every triangle of the triangulation, no point
of `P` lies in the interior of the circle through its three vertices (its circumcircle). -/
def isDelaunay (P : Finset (ℝ × ℝ))
    (tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  ∀ t ∈ tris, ∀ p ∈ P, ¬ inCircumcircleInterior t.1 t.2.1 t.2.2 p

end

/-! ### Squared distances, orientation and circumcenters -/

/-- The squared Euclidean distance, in the coordinate form used by `inCircumcircleInterior`. -/
private def sqDist (o p : ℝ × ℝ) : ℝ := (o.1 - p.1) ^ 2 + (o.2 - p.2) ^ 2

private theorem planarTurn_eq (a b c : ℝ × ℝ) :
    planarTurn a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by
  simp [planarTurn, Matrix.det_fin_two_of]

private theorem collinear_of_planarTurn_eq_zero {a b c : ℝ × ℝ} (h : planarTurn a b c = 0) :
    Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  rw [planarTurn_eq] at h
  by_cases hab : a = b
  · subst hab
    simpa using collinear_pair ℝ a c
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  refine ⟨b - a, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
  by_cases h1 : b.1 - a.1 = 0
  · have h2 : b.2 - a.2 ≠ 0 := by
      intro h2
      exact hab (Prod.ext (by linarith) (by linarith))
    have hc : c.1 - a.1 = 0 := by
      have : (b.2 - a.2) * (c.1 - a.1) = 0 := by rw [h1] at h; linarith
      exact (mul_eq_zero.mp this).resolve_left h2
    refine ⟨(c.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
    · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, h1]
      linarith
    · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      ring
  · refine ⟨(c.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
    · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp
      ring
    · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      linear_combination h

/-- The circumcenter of three noncollinear points, by Cramer's rule. -/
private noncomputable def planarCircumcenter (a b c : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 + ((c.2 - a.2) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) -
      (b.2 - a.2) * ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2)) / (2 * planarTurn a b c),
    a.2 + ((b.1 - a.1) * ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) -
      (c.1 - a.1) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)) / (2 * planarTurn a b c))

private theorem sqDist_planarCircumcenter {a b c : ℝ × ℝ} (h : planarTurn a b c ≠ 0) :
    sqDist (planarCircumcenter a b c) b = sqDist (planarCircumcenter a b c) a ∧
      sqDist (planarCircumcenter a b c) c = sqDist (planarCircumcenter a b c) a := by
  set o := planarCircumcenter a b c with ho
  have hD : 2 * planarTurn a b c ≠ 0 := mul_ne_zero two_ne_zero h
  have hx : (o.1 - a.1) * (2 * planarTurn a b c) = (c.2 - a.2) * ((b.1 - a.1) ^ 2 +
      (b.2 - a.2) ^ 2) - (b.2 - a.2) * ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) := by
    rw [ho, planarCircumcenter, add_sub_cancel_left, div_mul_cancel₀ _ hD]
  have hy : (o.2 - a.2) * (2 * planarTurn a b c) = (b.1 - a.1) * ((c.1 - a.1) ^ 2 +
      (c.2 - a.2) ^ 2) - (c.1 - a.1) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
    rw [ho, planarCircumcenter, add_sub_cancel_left, div_mul_cancel₀ _ hD]
  rw [planarTurn_eq] at hx hy hD
  constructor
  · have : (sqDist o b - sqDist o a) * (2 * ((b.1 - a.1) * (c.2 - a.2) -
        (b.2 - a.2) * (c.1 - a.1))) = 0 := by
      simp only [sqDist]
      linear_combination (-2 * (b.1 - a.1)) * hx + (-2 * (b.2 - a.2)) * hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hD)
  · have : (sqDist o c - sqDist o a) * (2 * ((b.1 - a.1) * (c.2 - a.2) -
        (b.2 - a.2) * (c.1 - a.1))) = 0 := by
      simp only [sqDist]
      linear_combination (-2 * (c.1 - a.1)) * hx + (-2 * (c.2 - a.2)) * hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hD)

/-- Points equidistant from three noncollinear points coincide. -/
private theorem eq_of_equidistant {a b c o o' : ℝ × ℝ} (h : planarTurn a b c ≠ 0)
    (hb : sqDist o b = sqDist o a) (hc : sqDist o c = sqDist o a)
    (hb' : sqDist o' b = sqDist o' a) (hc' : sqDist o' c = sqDist o' a) : o = o' := by
  rw [planarTurn_eq] at h
  simp only [sqDist] at hb hc hb' hc'
  have e1 : (o.1 - o'.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
    linear_combination (-(c.2 - a.2) / 2) * (hb - hb') + ((b.2 - a.2) / 2) * (hc - hc')
  have e2 : (o.2 - o'.2) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
    linear_combination ((c.1 - a.1) / 2) * (hb - hb') - ((b.1 - a.1) / 2) * (hc - hc')
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right h))
    (sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right h))

private theorem sqDist_pos_of_ne {o a b : ℝ × ℝ} (h : sqDist o b = sqDist o a) (hab : a ≠ b) :
    0 < sqDist o a := by
  unfold sqDist at *
  by_contra hle
  have h1 : o.1 - a.1 = 0 := by nlinarith [sq_nonneg (o.1 - a.1), sq_nonneg (o.2 - a.2)]
  have h2 : o.2 - a.2 = 0 := by nlinarith [sq_nonneg (o.1 - a.1), sq_nonneg (o.2 - a.2)]
  have h3 : o.1 - b.1 = 0 := by
    nlinarith [sq_nonneg (o.1 - b.1), sq_nonneg (o.2 - b.2), sq_nonneg (o.1 - a.1),
      sq_nonneg (o.2 - a.2)]
  have h4 : o.2 - b.2 = 0 := by
    nlinarith [sq_nonneg (o.1 - b.1), sq_nonneg (o.2 - b.2), sq_nonneg (o.1 - a.1),
      sq_nonneg (o.2 - a.2)]
  exact hab (Prod.ext (by linarith) (by linarith))

private theorem inCircumcircleInterior_of_lt {a b c o p : ℝ × ℝ} (hab : a ≠ b)
    (hb : sqDist o b = sqDist o a) (hc : sqDist o c = sqDist o a) (hp : sqDist o p < sqDist o a) :
    inCircumcircleInterior a b c p := by
  have hpos := sqDist_pos_of_ne hb hab
  refine ⟨o, Real.sqrt (sqDist o a), Real.sqrt_pos.mpr hpos, ?_, ?_, ?_, ?_⟩ <;>
    rw [Real.sq_sqrt hpos.le] <;> simp only [sqDist] at * <;> linarith

private theorem cocircular_of_eq {a b c o p : ℝ × ℝ} (hab : a ≠ b)
    (hb : sqDist o b = sqDist o a) (hc : sqDist o c = sqDist o a) (hp : sqDist o p = sqDist o a) :
    cocircular a b c p := by
  have hpos := sqDist_pos_of_ne hb hab
  refine ⟨o, Real.sqrt (sqDist o a), Real.sqrt_pos.mpr hpos, ?_, ?_, ?_, ?_⟩ <;>
    rw [Real.sq_sqrt hpos.le] <;> simp only [sqDist] at * <;> linarith

private theorem sqDist_nonneg (o p : ℝ × ℝ) : 0 ≤ sqDist o p := by
  unfold sqDist
  positivity

private theorem eq_of_sqDist_eq_zero {o p : ℝ × ℝ} (h : sqDist o p = 0) : o = p := by
  unfold sqDist at h
  have h1 : o.1 - p.1 = 0 := by nlinarith [sq_nonneg (o.1 - p.1), sq_nonneg (o.2 - p.2)]
  have h2 : o.2 - p.2 = 0 := by nlinarith [sq_nonneg (o.1 - p.1), sq_nonneg (o.2 - p.2)]
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-! ### Affine functions on convex hulls -/

/-- A difference of squared distances is affine, so it commutes with convex combinations. -/
private theorem sum_mul_sqDist_sub_sqDist (V : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ)
    (hw : ∑ y ∈ V, w y = 1) (c c' : ℝ × ℝ) (k : ℝ) :
    ∑ y ∈ V, w y * (sqDist c y - sqDist c' y + k) =
      sqDist c (∑ y ∈ V, w y • y) - sqDist c' (∑ y ∈ V, w y • y) + k := by
  have h1 : ∑ y ∈ V, w y * (sqDist c y - sqDist c' y + k) =
      2 * (c'.1 - c.1) * ∑ y ∈ V, w y * y.1 + 2 * (c'.2 - c.2) * ∑ y ∈ V, w y * y.2 +
        (c.1 ^ 2 + c.2 ^ 2 - c'.1 ^ 2 - c'.2 ^ 2 + k) * ∑ y ∈ V, w y := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [sqDist]
    ring
  rw [h1, hw]
  simp only [sqDist, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem nonneg_of_mem_convexHull {V : Finset (ℝ × ℝ)} {c c' u : ℝ × ℝ} {k : ℝ}
    (hV : ∀ y ∈ V, 0 ≤ sqDist c y - sqDist c' y + k)
    (hu : u ∈ convexHull ℝ (↑V : Set (ℝ × ℝ))) : 0 ≤ sqDist c u - sqDist c' u + k := by
  obtain ⟨w, hw0, hw1, hwu⟩ := Finset.mem_convexHull'.mp hu
  rw [← hwu, ← sum_mul_sqDist_sub_sqDist V w hw1]
  exact Finset.sum_nonneg fun y hy => mul_nonneg (hw0 y hy) (hV y hy)

/-- If an affine function is nonnegative on `V` and nonpositive at a point `u` of the convex
hull of `V`, then `u` lies in the convex hull of the zeros of the function in `V`. -/
private theorem mem_convexHull_filter_of_nonneg {V : Finset (ℝ × ℝ)} {c c' u : ℝ × ℝ} {k : ℝ}
    (hV : ∀ y ∈ V, 0 ≤ sqDist c y - sqDist c' y + k)
    (hu : u ∈ convexHull ℝ (↑V : Set (ℝ × ℝ))) (hgu : sqDist c u - sqDist c' u + k ≤ 0) :
    u ∈ convexHull ℝ
      (↑(V.filter fun y => sqDist c y - sqDist c' y + k = 0) : Set (ℝ × ℝ)) := by
  obtain ⟨w, hw0, hw1, hwu⟩ := Finset.mem_convexHull'.mp hu
  have hsum := sum_mul_sqDist_sub_sqDist V w hw1 c c' k
  rw [hwu] at hsum
  have hnn : ∀ y ∈ V, 0 ≤ w y * (sqDist c y - sqDist c' y + k) := fun y hy =>
    mul_nonneg (hw0 y hy) (hV y hy)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm (hsum ▸ hgu) (Finset.sum_nonneg hnn))
  have hw' : ∀ y ∈ V, w y ≠ 0 → sqDist c y - sqDist c' y + k = 0 := fun y hy hne =>
    (mul_eq_zero.mp (hzero y hy)).resolve_left hne
  refine Finset.mem_convexHull'.mpr ⟨w, fun y hy => hw0 y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne fun y hy hne => hw' y hy hne, hw1]
  · rw [Finset.sum_filter_of_ne fun y hy hne => hw' y hy fun h => hne (by rw [h, zero_smul]),
      hwu]

/-- A point outside the open disk that lies in the convex hull of points on its boundary
circle is one of those points. -/
private theorem mem_of_mem_convexHull_of_le {V : Finset (ℝ × ℝ)} {o p : ℝ × ℝ} {ρ : ℝ}
    (hV : ∀ y ∈ V, sqDist o y = ρ) (hp : p ∈ convexHull ℝ (↑V : Set (ℝ × ℝ)))
    (hρ : ρ ≤ sqDist o p) : p ∈ V := by
  by_contra hpV
  have h := mem_convexHull_filter_of_nonneg (c := p) (c' := o) (k := ρ)
    (fun y hy => by rw [hV y hy, sub_add_cancel]; exact sqDist_nonneg p y) hp
    (by simp only [sqDist, sub_self] at hρ ⊢; linarith)
  have hempty : (V.filter fun y => sqDist p y - sqDist o y + ρ = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro y hy hy0
    rw [hV y hy, sub_add_cancel] at hy0
    exact hpV (eq_of_sqDist_eq_zero hy0 ▸ hy)
  rw [hempty, Finset.coe_empty, convexHull_empty] at h
  exact h

/-! ### Interiors of convex hulls in the plane -/

private theorem interior_convexHull_nonempty_iff_not_collinear {s : Set (ℝ × ℝ)} :
    (interior (convexHull ℝ s)).Nonempty ↔ ¬ Collinear ℝ s := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, collinear_iff_finrank_le_one]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using collinear_iff_finrank_le_one.mp (collinear_empty ℝ (ℝ × ℝ))
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hs]
  have hle := Submodule.finrank_le (vectorSpan ℝ s)
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  rw [h2] at hle
  constructor
  · intro htop
    rw [htop, finrank_top, h2]
    norm_num
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h2]
    omega

private theorem interior_segment_eq_empty (u v : ℝ × ℝ) : interior (segment ℝ u v) = ∅ := by
  rw [← convexHull_pair, ← Set.not_nonempty_iff_eq_empty,
    interior_convexHull_nonempty_iff_not_collinear, not_not]
  exact collinear_pair ℝ u v

private theorem disjoint_interior_of_inter {F1 F2 : Set (ℝ × ℝ)}
    (h : Disjoint F1 F2 ∨ (∃ v, F1 ∩ F2 = {v}) ∨ ∃ u v, F1 ∩ F2 = segment ℝ u v) :
    Disjoint (interior F1) (interior F2) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  rcases h with h | ⟨v, h⟩ | ⟨u, v, h⟩
  · rw [Set.disjoint_iff_inter_eq_empty.mp h, interior_empty]
  · rw [h, ← segment_same ℝ v]
    exact interior_segment_eq_empty v v
  · rw [h]
    exact interior_segment_eq_empty u v

/-! ### Lexicographically sorted triples -/

private theorem lex_le_of_mem {x y z w : ℝ × ℝ} (h1 : toLex x < toLex y) (h2 : toLex y < toLex z)
    (hw : w ∈ ({x, y, z} : Set (ℝ × ℝ))) : toLex x ≤ toLex w := by
  rcases hw with rfl | rfl | rfl
  · exact le_rfl
  · exact h1.le
  · exact (h1.trans h2).le

private theorem le_lex_of_mem {x y z w : ℝ × ℝ} (h1 : toLex x < toLex y) (h2 : toLex y < toLex z)
    (hw : w ∈ ({x, y, z} : Set (ℝ × ℝ))) : toLex w ≤ toLex z := by
  rcases hw with rfl | rfl | rfl
  · exact (h1.trans h2).le
  · exact h2.le
  · exact le_rfl

/-- A triple sorted in lexicographic order is determined by its set of vertices. -/
private theorem eq_of_lex_sorted {t s : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
    (ht1 : toLex t.1 < toLex t.2.1) (ht2 : toLex t.2.1 < toLex t.2.2)
    (hs1 : toLex s.1 < toLex s.2.1) (hs2 : toLex s.2.1 < toLex s.2.2)
    (h : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) = {s.1, s.2.1, s.2.2}) : t = s := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := s
  simp only at ht1 ht2 hs1 hs2 h
  have mem : ∀ w, w ∈ ({a, b, c} : Set (ℝ × ℝ)) → w ∈ ({a', b', c'} : Set (ℝ × ℝ)) :=
    fun w hw => h ▸ hw
  have mem' : ∀ w, w ∈ ({a', b', c'} : Set (ℝ × ℝ)) → w ∈ ({a, b, c} : Set (ℝ × ℝ)) :=
    fun w hw => h ▸ hw
  have ha : a = a' := toLex_inj.mp (le_antisymm
    (lex_le_of_mem ht1 ht2 (mem' a' (Set.mem_insert _ _)))
    (lex_le_of_mem hs1 hs2 (mem a (Set.mem_insert _ _))))
  have hc : c = c' := toLex_inj.mp (le_antisymm
    (le_lex_of_mem hs1 hs2 (mem c (by simp)))
    (le_lex_of_mem ht1 ht2 (mem' c' (by simp))))
  subst ha hc
  have hb := mem b (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with hb | hb | hb
  · exact absurd (hb ▸ ht1) (lt_irrefl _)
  · rw [hb]
  · exact absurd (hb ▸ ht2) (lt_irrefl _)

private theorem exists_lex_sorted {a b c : ℝ × ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), toLex t.1 < toLex t.2.1 ∧ toLex t.2.1 < toLex t.2.2 ∧
      ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) = {a, b, c} := by
  have hab' : toLex a ≠ toLex b := fun h => hab (toLex_inj.mp h)
  have hac' : toLex a ≠ toLex c := fun h => hac (toLex_inj.mp h)
  have hbc' : toLex b ≠ toLex c := fun h => hbc (toLex_inj.mp h)
  rcases hab'.lt_or_gt with h1 | h1 <;> rcases hac'.lt_or_gt with h2 | h2 <;>
    rcases hbc'.lt_or_gt with h3 | h3
  · exact ⟨(a, b, c), h1, h3, rfl⟩
  · exact ⟨(a, c, b), h2, h3, congrArg (insert a) (Set.pair_comm c b)⟩
  · exact absurd (h1.trans h3) (lt_asymm h2)
  · exact ⟨(c, a, b), h2, h1,
      (Set.insert_comm c a {b}).trans (congrArg (insert a) (Set.pair_comm c b))⟩
  · exact ⟨(b, a, c), h1, h2, Set.insert_comm b a {c}⟩
  · exact absurd (h2.trans h3) (lt_asymm h1)
  · exact ⟨(b, c, a), h3, h2,
      (congrArg (insert b) (Set.pair_comm c a)).trans (Set.insert_comm b a {c})⟩
  · exact ⟨(c, b, a), h3, h1, (congrArg (insert c) (Set.pair_comm b a)).trans
      ((Set.insert_comm c a {b}).trans (congrArg (insert a) (Set.pair_comm c b)))⟩

private theorem isTriangleEdge_of_mem {a b c u v : ℝ × ℝ} (hu : u = a ∨ u = b ∨ u = c)
    (hv : v = a ∨ v = b ∨ v = c) (huv : u ≠ v) : isTriangleEdge a b c u v := by
  unfold isTriangleEdge
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | tauto

/-! ### Intersections of empty-circle triangles -/

/-- Two empty-circle triangles with different vertex sets meet in the convex hull of their
common vertices, so they are disjoint or share exactly one vertex or one edge. -/
private theorem inter_filledTriangle_cases {P : Finset (ℝ × ℝ)} {a1 b1 c1 a2 b2 c2 o1 o2 : ℝ × ℝ}
    {ρ1 ρ2 : ℝ}
    (hP1 : a1 ∈ P ∧ b1 ∈ P ∧ c1 ∈ P) (hP2 : a2 ∈ P ∧ b2 ∈ P ∧ c2 ∈ P)
    (h1 : sqDist o1 a1 = ρ1 ∧ sqDist o1 b1 = ρ1 ∧ sqDist o1 c1 = ρ1)
    (h2 : sqDist o2 a2 = ρ2 ∧ sqDist o2 b2 = ρ2 ∧ sqDist o2 c2 = ρ2)
    (hle1 : ∀ p ∈ P, ρ1 ≤ sqDist o1 p) (hle2 : ∀ p ∈ P, ρ2 ≤ sqDist o2 p)
    (heq2 : ∀ p ∈ P, sqDist o2 p = ρ2 → p = a2 ∨ p = b2 ∨ p = c2)
    (hne : ({a1, b1, c1} : Set (ℝ × ℝ)) ≠ {a2, b2, c2}) :
    Disjoint (filledTriangle a1 b1 c1) (filledTriangle a2 b2 c2) ∨
      (∃ v, filledTriangle a1 b1 c1 ∩ filledTriangle a2 b2 c2 = {v} ∧
        (v = a1 ∨ v = b1 ∨ v = c1) ∧ (v = a2 ∨ v = b2 ∨ v = c2)) ∨
      (∃ u v, isTriangleEdge a1 b1 c1 u v ∧ isTriangleEdge a2 b2 c2 u v ∧
        filledTriangle a1 b1 c1 ∩ filledTriangle a2 b2 c2 = segment ℝ u v) := by
  obtain ⟨V1, hV1⟩ : ∃ V : Finset (ℝ × ℝ), V = {a1, b1, c1} := ⟨_, rfl⟩
  obtain ⟨V2, hV2⟩ : ∃ V : Finset (ℝ × ℝ), V = {a2, b2, c2} := ⟨_, rfl⟩
  have hF1 : filledTriangle a1 b1 c1 = convexHull ℝ (↑V1 : Set (ℝ × ℝ)) := by
    simp [filledTriangle, hV1]
  have hF2 : filledTriangle a2 b2 c2 = convexHull ℝ (↑V2 : Set (ℝ × ℝ)) := by
    simp [filledTriangle, hV2]
  have hm1 : ∀ y ∈ V1, y ∈ P ∧ sqDist o1 y = ρ1 := by
    intro y hy
    simp only [hV1, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> tauto
  have hm2 : ∀ y ∈ V2, y ∈ P ∧ sqDist o2 y = ρ2 := by
    intro y hy
    simp only [hV2, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> tauto
  have hg1 : ∀ y ∈ V1, 0 ≤ sqDist o2 y - sqDist o1 y + (ρ1 - ρ2) := fun y hy => by
    linarith [hle2 y (hm1 y hy).1, (hm1 y hy).2]
  have hg2 : ∀ y ∈ V2, 0 ≤ sqDist o1 y - sqDist o2 y + (ρ2 - ρ1) := fun y hy => by
    linarith [hle1 y (hm2 y hy).1, (hm2 y hy).2]
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℝ × ℝ),
      S = V1.filter fun y => sqDist o2 y - sqDist o1 y + (ρ1 - ρ2) = 0 := ⟨_, rfl⟩
  have hS1 : S ⊆ V1 := hS ▸ Finset.filter_subset _ _
  have hS2 : S ⊆ V2 := by
    intro y hy
    rw [hS, Finset.mem_filter] at hy
    have := heq2 y (hm1 y hy.1).1 (by linarith [(hm1 y hy.1).2, hy.2])
    simpa [hV2] using this
  have hinter : filledTriangle a1 b1 c1 ∩ filledTriangle a2 b2 c2 =
      convexHull ℝ (↑S : Set (ℝ × ℝ)) := by
    apply Set.Subset.antisymm
    · rintro u ⟨hu1, hu2⟩
      rw [hF1] at hu1
      rw [hF2] at hu2
      have := nonneg_of_mem_convexHull hg2 hu2
      rw [hS]
      exact mem_convexHull_filter_of_nonneg hg1 hu1 (by linarith)
    · intro u hu
      exact ⟨hF1 ▸ convexHull_mono (Finset.coe_subset.mpr hS1) hu,
        hF2 ▸ convexHull_mono (Finset.coe_subset.mpr hS2) hu⟩
  have hv1 : ∀ v ∈ S, v = a1 ∨ v = b1 ∨ v = c1 := fun v hv => by simpa [hV1] using hS1 hv
  have hv2 : ∀ v ∈ S, v = a2 ∨ v = b2 ∨ v = c2 := fun v hv => by simpa [hV2] using hS2 hv
  have hcard1 : V1.card ≤ 3 := hV1 ▸ Finset.card_le_three
  have hcard2 : V2.card ≤ 3 := hV2 ▸ Finset.card_le_three
  have hcard : S.card ≤ 3 := (Finset.card_le_card hS1).trans hcard1
  interval_cases h : S.card
  · left
    rw [Finset.card_eq_zero] at h
    rw [Set.disjoint_iff_inter_eq_empty, hinter, h, Finset.coe_empty, convexHull_empty]
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    have hvS : v ∈ S := hv ▸ Finset.mem_singleton_self v
    right; left
    exact ⟨v, by rw [hinter, hv, Finset.coe_singleton, convexHull_singleton], hv1 v hvS,
      hv2 v hvS⟩
  · obtain ⟨u, v, huv, hS'⟩ := Finset.card_eq_two.mp h
    have hu : u ∈ S := hS' ▸ Finset.mem_insert_self u {v}
    have hv : v ∈ S := hS' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    right; right
    refine ⟨u, v, isTriangleEdge_of_mem (hv1 u hu) (hv1 v hv) huv,
      isTriangleEdge_of_mem (hv2 u hu) (hv2 v hv) huv, ?_⟩
    rw [hinter, hS', Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
  · exfalso
    apply hne
    have e1 : S = V1 := Finset.eq_of_subset_of_card_le hS1 (h ▸ hcard1)
    have e2 : S = V2 := Finset.eq_of_subset_of_card_le hS2 (h ▸ hcard2)
    have := congrArg (fun s : Finset (ℝ × ℝ) => (↑s : Set (ℝ × ℝ))) (e1.symm.trans e2)
    simpa [hV1, hV2] using this

/-! ### Covering the convex hull -/

private theorem exists_weights_of_mem_convexHull {a b c x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    ∃ la lb lc : ℝ, 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ la + lb + lc = 1 ∧
      la • a + lb • b + lc • c = x := by
  rw [convexHull_insert (Set.insert_nonempty b {c}), convexHull_pair] at hx
  obtain ⟨a', ha', y, hy, hxy⟩ := mem_convexJoin.mp hx
  rw [Set.mem_singleton_iff] at ha'
  rw [ha'] at hxy
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hxy
  obtain ⟨s', t', hs', ht', hst', rfl⟩ := hy
  refine ⟨s, t * s', t * t', hs, mul_nonneg ht hs', mul_nonneg ht ht',
    by linear_combination hst + t * hst', ?_⟩
  rw [smul_add, smul_smul, smul_smul, add_assoc]

private theorem mem_convexHull_of_weights {a b c x : ℝ × ℝ} {la lb lc : ℝ} (ha : 0 ≤ la)
    (hb : 0 ≤ lb) (hc : 0 ≤ lc) (h1 : la + lb + lc = 1) (hx : la • a + lb • b + lc • c = x) :
    x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  refine mem_convexHull_of_exists_fintype ![la, lb, lc] ![a, b, c] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simpa
  · simpa [Fin.sum_univ_three] using h1
  · intro i
    fin_cases i <;> simp
  · simpa [Fin.sum_univ_three] using hx

/-- Among the indices with positive weight `m`, one minimizes the ratio `l / m`. -/
private theorem exists_min_ratio {la lb lc ma mb mc : ℝ} (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hlc : 0 ≤ lc) (hm : ma + mb + mc = 1) :
    (0 < ma ∧ la * mb ≤ lb * ma ∧ la * mc ≤ lc * ma) ∨
      (0 < mb ∧ lb * ma ≤ la * mb ∧ lb * mc ≤ lc * mb) ∨
      (0 < mc ∧ lc * ma ≤ la * mc ∧ lc * mb ≤ lb * mc) := by
  have key : ∀ {lj mj li mi : ℝ}, 0 < mj → 0 ≤ lj → 0 ≤ li →
      (0 < mi → lj / mj ≤ li / mi) → lj * mi ≤ li * mj := by
    intro lj mj li mi hj hlj hli h
    rcases lt_or_ge 0 mi with hi | hi
    · exact (div_le_div_iff₀ hj hi).mp (h hi)
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hlj hi, mul_nonneg hli hj.le]
  let l : Fin 3 → ℝ := ![la, lb, lc]
  let m : Fin 3 → ℝ := ![ma, mb, mc]
  have hne : (Finset.univ.filter fun i => 0 < m i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h0 := h (Finset.mem_univ 0)
    have h1 := h (Finset.mem_univ 1)
    have h2 := h (Finset.mem_univ 2)
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, not_lt] at h0 h1 h2
    linarith
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun i => l i / m i) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  have h0 := hmin 0
  have h1 := hmin 1
  have h2 := hmin 2
  fin_cases j <;>
    simp only [l, m, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hj h0 h1 h2
  · exact Or.inl ⟨hj, key hj hla hlb h1, key hj hla hlc h2⟩
  · exact Or.inr (Or.inl ⟨hj, key hj hlb hla h0, key hj hlb hlc h2⟩)
  · exact Or.inr (Or.inr ⟨hj, key hj hlc hla h0, key hj hlc hlb h1⟩)

private theorem mem_fan_aux {a b c p : ℝ × ℝ} {la lb lc ma mb mc : ℝ} (hla : 0 ≤ la)
    (hl : la + lb + lc = 1) (hm : ma + mb + mc = 1)
    (hp : ma • a + mb • b + mc • c = p) (h0 : 0 < ma) (h1 : la * mb ≤ lb * ma)
    (h2 : la * mc ≤ lc * ma) :
    la • a + lb • b + lc • c ∈ convexHull ℝ ({p, b, c} : Set (ℝ × ℝ)) := by
  have hs : la / ma * ma = la := div_mul_cancel₀ la h0.ne'
  refine mem_convexHull_of_weights (la := la / ma) (lb := lb - la / ma * mb)
    (lc := lc - la / ma * mc)
    (div_nonneg hla h0.le) ?_ ?_ (by linear_combination hl - (la / ma) * hm + hs) ?_
  · rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ h0]
    exact h1
  · rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ h0]
    exact h2
  · rw [← hp]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination a.1 * hs
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination a.2 * hs

/-- For any point `p`, the three triangles obtained from `a b c` by replacing one vertex by
`p` cover the triangle `a b c`. -/
private theorem mem_fan {a b c x : ℝ × ℝ} (p : ℝ × ℝ) (h : planarTurn a b c ≠ 0)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    x ∈ convexHull ℝ ({p, b, c} : Set (ℝ × ℝ)) ∨
      x ∈ convexHull ℝ ({p, a, c} : Set (ℝ × ℝ)) ∨
      x ∈ convexHull ℝ ({p, a, b} : Set (ℝ × ℝ)) := by
  obtain ⟨la, lb, lc, hla, hlb, hlc, hl, rfl⟩ := exists_weights_of_mem_convexHull hx
  have hm : planarTurn p b c / planarTurn a b c + planarTurn a p c / planarTurn a b c +
      planarTurn a b p / planarTurn a b c = 1 := by
    rw [← add_div, ← add_div, div_eq_one_iff_eq h]
    simp only [planarTurn_eq]
    ring
  have hp : (planarTurn p b c / planarTurn a b c) • a +
      (planarTurn a p c / planarTurn a b c) • b +
      (planarTurn a b p / planarTurn a b c) • c = p := by
    have h' := h
    rw [planarTurn_eq] at h'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, planarTurn_eq]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, planarTurn_eq]
      field_simp
      ring
  generalize planarTurn p b c / planarTurn a b c = ma at hm hp
  generalize planarTurn a p c / planarTurn a b c = mb at hm hp
  generalize planarTurn a b p / planarTurn a b c = mc at hm hp
  rcases exists_min_ratio hla hlb hlc hm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl (mem_fan_aux hla hl hm hp h0 h1 h2)
  · refine Or.inr (Or.inl ?_)
    have := mem_fan_aux (a := b) (b := a) (c := c) (p := p) hlb (by linarith) (by linarith)
      (by rw [← hp]; abel) h0 h1 h2
    rwa [add_comm (lb • b) (la • a)] at this
  · refine Or.inr (Or.inr ?_)
    have := mem_fan_aux (a := c) (b := a) (c := b) (p := p) hlc (by linarith) (by linarith)
      (by rw [← hp]; abel) h0 h1 h2
    rwa [add_comm (lc • c), add_right_comm] at this

private theorem sqDist_smul_add_smul (c u v : ℝ × ℝ) {α β : ℝ} (h : α + β = 1) :
    sqDist c (α • u + β • v) = α * sqDist c u + β * sqDist c v - α * β * sqDist u v := by
  obtain rfl : β = 1 - α := by linarith
  simp only [sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Replacing a triangle by one through a point `p` strictly inside its circumcircle lowers
the gap between the squared circumradius and the squared distance from the circumcenter to
`x`, provided `x` gets positive weight on `p`. -/
private theorem gap_lt_of_mem_fan {p q r x o o' : ℝ × ℝ} {ρ : ℝ}
    (hx : x ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ))) (hxqr : x ∉ segment ℝ q r)
    (hp : sqDist o p < ρ) (hq : sqDist o q ≤ ρ) (hr : sqDist o r ≤ ρ)
    (hq' : sqDist o' q = sqDist o' p) (hr' : sqDist o' r = sqDist o' p) :
    sqDist o' p - sqDist o' x < ρ - sqDist o x := by
  rw [convexHull_insert (Set.insert_nonempty q {r}), convexHull_pair] at hx
  obtain ⟨p', hp', y, hy, hxy⟩ := mem_convexJoin.mp hx
  rw [Set.mem_singleton_iff] at hp'
  rw [hp'] at hxy
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hxy
  obtain ⟨γ, δ, hγ, hδ, hγδ, rfl⟩ := hy
  have hα0 : 0 < α := by
    refine lt_of_le_of_ne hα fun h => hxqr ?_
    rw [← h, zero_smul, zero_add, show β = 1 by linarith, one_smul]
    exact ⟨γ, δ, hγ, hδ, hγδ, rfl⟩
  rw [sqDist_smul_add_smul o' _ _ hαβ, sqDist_smul_add_smul o _ _ hαβ,
    sqDist_smul_add_smul o' _ _ hγδ, sqDist_smul_add_smul o _ _ hγδ, hq', hr']
  have h5 : γ * sqDist o q + δ * sqDist o r ≤ ρ := by
    have : γ * ρ + δ * ρ = ρ := by rw [← add_mul, hγδ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hq hγ, mul_le_mul_of_nonneg_left hr hδ]
  obtain rfl : β = 1 - α := by linarith
  obtain rfl : δ = 1 - γ := by linarith
  nlinarith [mul_pos hα0 (sub_pos.mpr hp), mul_nonneg hβ (sub_nonneg.mpr h5)]

/-- A point of the convex hull of `P` that lies on no segment between points of `P` lies in
a triangle with three distinct vertices in `P` (Carathéodory's theorem in the plane). -/
private theorem exists_triangle_of_generic {P : Finset (ℝ × ℝ)} {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)))
    (hgen : ∀ p ∈ P, ∀ q ∈ P, x ∉ segment ℝ p q) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨t, htP, hti, hxt⟩ := hx
  have hcard : t.card ≤ 3 := by
    have h1 := hti.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → ℝ × ℝ)))
    have h3 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
    rw [Fintype.card_coe] at h1
    omega
  have hmem : ∀ y ∈ t, y ∈ P := fun y hy => Finset.mem_coe.mp (htP (Finset.mem_coe.mpr hy))
  interval_cases h : t.card
  · rw [Finset.card_eq_zero] at h
    subst h
    simp at hxt
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
    subst hxt
    have hxP := hmem x (Finset.mem_singleton_self x)
    exact absurd (left_mem_segment ℝ x x) (hgen x hxP x hxP)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hxt
    exact absurd hxt (hgen a (hmem a (by simp)) b (hmem b (by simp)))
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
    refine ⟨a, hmem a (by simp), b, hmem b (by simp), c, hmem c (by simp), hab, hac, hbc, ?_⟩
    simpa using hxt

private theorem dense_compl_segments (P : Finset (ℝ × ℝ)) :
    Dense (⋂ pq ∈ (↑(P ×ˢ P) : Set ((ℝ × ℝ) × (ℝ × ℝ))), (segment ℝ pq.1 pq.2)ᶜ) := by
  rw [← Set.sInter_image]
  refine ((P ×ˢ P).finite_toSet.image _).dense_sInter ?_ ?_ <;> rw [Set.forall_mem_image] <;>
    intro pq _
  · rw [isOpen_compl_iff, ← convexHull_pair]
    exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed
  · rw [← interior_eq_empty_iff_dense_compl]
    exact interior_segment_eq_empty _ _

/-- A point in general position with respect to `P` lies in an empty-circle triangle: take a
triangle through it that minimizes the gap between its squared circumradius and the squared
distance from its circumcenter to the point. -/
private theorem exists_empty_triangle {P : Finset (ℝ × ℝ)}
    (hturn : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → planarTurn a b c ≠ 0)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)))
    (hgen : ∀ p ∈ P, ∀ q ∈ P, x ∉ segment ℝ p q) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ p ∈ P, ¬ inCircumcircleInterior a b c p) ∧
      x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), C = (P ×ˢ P ×ˢ P).filter
      fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        x ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := ⟨_, rfl⟩
  have hCmem : ∀ a b c : ℝ × ℝ, (a, b, c) ∈ C ↔ (a ∈ P ∧ b ∈ P ∧ c ∈ P) ∧ a ≠ b ∧ a ≠ c ∧
      b ≠ c ∧ x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
    intro a b c
    rw [hC, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  have hne : C.Nonempty := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hx'⟩ := exists_triangle_of_generic hx hgen
    exact ⟨(a, b, c), (hCmem a b c).mpr ⟨⟨ha, hb, hc⟩, hab, hac, hbc, hx'⟩⟩
  obtain ⟨⟨a, b, c⟩, hT, hmin⟩ := Finset.exists_min_image C (fun t =>
    sqDist (planarCircumcenter t.1 t.2.1 t.2.2) t.1 -
      sqDist (planarCircumcenter t.1 t.2.1 t.2.2) x) hne
  obtain ⟨⟨ha, hb, hc⟩, hab, hac, hbc, hxT⟩ := (hCmem a b c).mp hT
  refine ⟨a, ha, b, hb, c, hc, hab, hac, hbc, ?_, hxT⟩
  rintro p hp ⟨o₁, r, -, h1, h2, h3, h4⟩
  have hD := hturn a ha b hb c hc hab hac hbc
  obtain ⟨hob, hoc⟩ := sqDist_planarCircumcenter hD
  have ho₁ : o₁ = planarCircumcenter a b c := eq_of_equidistant hD
    (show sqDist o₁ b = sqDist o₁ a by simp only [sqDist]; linarith)
    (show sqDist o₁ c = sqDist o₁ a by simp only [sqDist]; linarith) hob hoc
  have hpo : sqDist (planarCircumcenter a b c) p < sqDist (planarCircumcenter a b c) a := by
    rw [← ho₁]
    simp only [sqDist]
    linarith
  have hpa : p ≠ a := fun h => by rw [h] at hpo; exact lt_irrefl _ hpo
  have hpb : p ≠ b := fun h => by rw [h, hob] at hpo; exact lt_irrefl _ hpo
  have hpc : p ≠ c := fun h => by rw [h, hoc] at hpo; exact lt_irrefl _ hpo
  have step : ∀ q ∈ P, ∀ r ∈ P, q ≠ r → p ≠ q → p ≠ r →
      sqDist (planarCircumcenter a b c) q = sqDist (planarCircumcenter a b c) a →
      sqDist (planarCircumcenter a b c) r = sqDist (planarCircumcenter a b c) a →
      x ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) → False := by
    intro q hq r hr hqr hpq hpr hoq hor hx'
    have h5 := hmin (p, q, r) ((hCmem p q r).mpr ⟨⟨hp, hq, hr⟩, hpq, hpr, hqr, hx'⟩)
    obtain ⟨hq', hr'⟩ := sqDist_planarCircumcenter (hturn p hp q hq r hr hpq hpr hqr)
    have h6 := gap_lt_of_mem_fan hx' (hgen q hq r hr) hpo hoq.le hor.le hq' hr'
    simp only at h5
    linarith
  rcases mem_fan p hD hxT with h | h | h
  · exact step b hb c hc hbc hpb hpc hob hoc h
  · exact step a ha c hc hac hpa hpc rfl hoc h
  · exact step a ha b hb hab hpa hpb rfl hob h

private theorem inCircumcircleInterior_congr {a b c a' b' c' p : ℝ × ℝ}
    (h : ({a, b, c} : Set (ℝ × ℝ)) = {a', b', c'}) :
    inCircumcircleInterior a b c p ↔ inCircumcircleInterior a' b' c' p := by
  have key : ∀ a b c : ℝ × ℝ, inCircumcircleInterior a b c p ↔ ∃ o : ℝ × ℝ, ∃ r : ℝ, 0 < r ∧
      (∀ v ∈ ({a, b, c} : Set (ℝ × ℝ)), (o.1 - v.1) ^ 2 + (o.2 - v.2) ^ 2 = r ^ 2) ∧
      (o.1 - p.1) ^ 2 + (o.2 - p.2) ^ 2 < r ^ 2 := by
    intro a b c
    simp only [inCircumcircleInterior, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, and_assoc]
  rw [key, key, h]

private theorem mem_of_isTriangleEdge {a b c u v : ℝ × ℝ} (h : isTriangleEdge a b c u v) :
    (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) := by
  unfold isTriangleEdge at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

/-- Every point of the convex hull of `P` lies in a triangle of `tris`, provided `tris`
represents every empty-circle triangle of distinct points of `P`. Points on no segment
between points of `P` are dense in the hull, and the triangles form a closed set. -/
private theorem exists_mem_filledTriangle {P : Finset (ℝ × ℝ)}
    (hncol : ¬ Collinear ℝ (↑P : Set (ℝ × ℝ)))
    (hturn : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → planarTurn a b c ≠ 0)
    {tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (htris : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
      (∀ p ∈ P, ¬ inCircumcircleInterior a b c p) →
      ∃ t ∈ tris, filledTriangle t.1 t.2.1 t.2.2 = convexHull ℝ {a, b, c})
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (↑P : Set (ℝ × ℝ))) :
    ∃ t ∈ tris, x ∈ filledTriangle t.1 t.2.1 t.2.2 := by
  have hU : IsClosed (⋃ t ∈ tris, filledTriangle t.1 t.2.1 t.2.2) :=
    isClosed_biUnion_finset fun t _ => ((Set.toFinite _).isCompact_convexHull ℝ).isClosed
  have hG : interior (convexHull ℝ (↑P : Set (ℝ × ℝ))) ∩
      (⋂ pq ∈ (↑(P ×ˢ P) : Set ((ℝ × ℝ) × (ℝ × ℝ))), (segment ℝ pq.1 pq.2)ᶜ) ⊆
      ⋃ t ∈ tris, filledTriangle t.1 t.2.1 t.2.2 := by
    rintro y ⟨hy1, hy2⟩
    have hgen : ∀ p ∈ P, ∀ q ∈ P, y ∉ segment ℝ p q := fun p hp q hq =>
      Set.mem_iInter₂.mp hy2 (p, q) (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp, hq⟩))
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hemp, hyT⟩ :=
      exists_empty_triangle hturn (interior_subset hy1) hgen
    obtain ⟨t, ht, hft⟩ := htris a ha b hb c hc hab hac hbc hemp
    exact Set.mem_iUnion₂.mpr ⟨t, ht, hft ▸ hyT⟩
  have hint : (interior (convexHull ℝ (↑P : Set (ℝ × ℝ)))).Nonempty :=
    interior_convexHull_nonempty_iff_not_collinear.mpr hncol
  have hclosed : IsClosed (convexHull ℝ (↑P : Set (ℝ × ℝ))) :=
    (P.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hsub : convexHull ℝ (↑P : Set (ℝ × ℝ)) ⊆
      ⋃ t ∈ tris, filledTriangle t.1 t.2.1 t.2.2 :=
    calc convexHull ℝ (↑P : Set (ℝ × ℝ))
        = closure (interior (convexHull ℝ (↑P : Set (ℝ × ℝ)))) := by
          rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint,
            hclosed.closure_eq]
      _ ⊆ closure (interior (convexHull ℝ (↑P : Set (ℝ × ℝ))) ∩
          (⋂ pq ∈ (↑(P ×ˢ P) : Set ((ℝ × ℝ) × (ℝ × ℝ))), (segment ℝ pq.1 pq.2)ᶜ)) :=
          closure_minimal ((dense_compl_segments P).open_subset_closure_inter isOpen_interior)
            isClosed_closure
      _ ⊆ ⋃ t ∈ tris, filledTriangle t.1 t.2.1 t.2.2 := closure_minimal hG hU
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp (hsub hx)
  exact ⟨t, ht, hxt⟩

/-! ### Main results -/

/-- **A finite noncollinear planar point set in general position has a Delaunay
triangulation.** Let `P` be a finite set of points in the plane, not all on one line. Suppose
that no three distinct points of `P` are collinear and no four distinct points of `P` are
cocircular. Then `P` has a triangulation (`isTriangulation`) in which the open circumdisk of
every triangle contains no point of `P` (`isDelaunay`).

Source: [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 12, p. 75; Lecture 13,
p. 80)][mount2020cmsc754]. The statement also assumes that no three points are collinear. This
form, with no lower bound on the number of points, is derived here. -/
public theorem exists_isTriangulation_and_isDelaunay (P : Finset (ℝ × ℝ))
    (hncol : ¬ Collinear ℝ (↑P : Set (ℝ × ℝ)))
    (hgen3 : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
      a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (hgen4 : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ¬ cocircular a b c d) :
    ∃ tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      isTriangulation P tris ∧ isDelaunay P tris := by
  classical
  have hturn : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → planarTurn a b c ≠ 0 :=
    fun a ha b hb c hc hab hac hbc h =>
      hgen3 a ha b hb c hc hab hac hbc (collinear_of_planarTurn_eq_zero h)
  obtain ⟨tris, htris⟩ : ∃ tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      tris = (P ×ˢ P ×ˢ P).filter fun t => toLex t.1 < toLex t.2.1 ∧
        toLex t.2.1 < toLex t.2.2 ∧ ∀ p ∈ P, ¬ inCircumcircleInterior t.1 t.2.1 t.2.2 p :=
    ⟨_, rfl⟩
  have hmem : ∀ t, t ∈ tris ↔ (t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P) ∧ toLex t.1 < toLex t.2.1 ∧
      toLex t.2.1 < toLex t.2.2 ∧ ∀ p ∈ P, ¬ inCircumcircleInterior t.1 t.2.1 t.2.2 p := by
    intro t
    rw [htris, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  have hdist : ∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨-, h1, h2, -⟩ := (hmem t).mp ht
    exact ⟨fun h => lt_irrefl _ (h ▸ h1), fun h => lt_irrefl _ (h ▸ h1.trans h2),
      fun h => lt_irrefl _ (h ▸ h2)⟩
  have hdata : ∀ t ∈ tris, ∃ o : ℝ × ℝ, ∃ ρ : ℝ,
      (sqDist o t.1 = ρ ∧ sqDist o t.2.1 = ρ ∧ sqDist o t.2.2 = ρ) ∧ (∀ p ∈ P, ρ ≤ sqDist o p) ∧
      (∀ p ∈ P, sqDist o p = ρ → p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) := by
    intro t ht
    obtain ⟨⟨h1, h2, h3⟩, -, -, hemp⟩ := (hmem t).mp ht
    obtain ⟨d12, d13, d23⟩ := hdist t ht
    obtain ⟨hb, hc⟩ := sqDist_planarCircumcenter (hturn _ h1 _ h2 _ h3 d12 d13 d23)
    refine ⟨planarCircumcenter t.1 t.2.1 t.2.2, _, ⟨rfl, hb, hc⟩, fun p hp => ?_,
      fun p hp hpo => ?_⟩
    · by_contra hlt
      exact hemp p hp (inCircumcircleInterior_of_lt d12 hb hc (not_le.mp hlt))
    · by_contra hne
      simp only [not_or] at hne
      exact hgen4 _ h1 _ h2 _ h3 p hp d12 d13 (Ne.symm hne.1) d23 (Ne.symm hne.2.1)
        (Ne.symm hne.2.2) (cocircular_of_eq d12 hb hc hpo)
  have h6 : ∀ t ∈ tris, ∀ p ∈ P, p ∈ filledTriangle t.1 t.2.1 t.2.2 →
      p = t.1 ∨ p = t.2.1 ∨ p = t.2.2 := by
    intro t ht p hp hpt
    obtain ⟨o, ρ, ⟨e1, e2, e3⟩, hle, -⟩ := hdata t ht
    have := mem_of_mem_convexHull_of_le (V := {t.1, t.2.1, t.2.2}) (o := o) (ρ := ρ)
      (by simp [e1, e2, e3]) (by simpa [filledTriangle] using hpt) (hle p hp)
    simpa using this
  have hcov : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
      (∀ p ∈ P, ¬ inCircumcircleInterior a b c p) →
      ∃ t ∈ tris, filledTriangle t.1 t.2.1 t.2.2 = convexHull ℝ {a, b, c} := by
    intro a ha b hb c hc hab hac hbc hemp
    obtain ⟨t, h1, h2, hset⟩ := exists_lex_sorted hab hac hbc
    have hsub : ∀ v ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)), v ∈ P := by
      intro v hv
      rw [hset] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    refine ⟨t, (hmem t).mpr ⟨⟨hsub _ (by simp), hsub _ (by simp), hsub _ (by simp)⟩, h1, h2,
      fun p hp => (inCircumcircleInterior_congr hset).not.mpr (hemp p hp)⟩, ?_⟩
    rw [filledTriangle, hset]
  have h4 : ∀ p, p ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)) ↔
      ∃ t ∈ tris, p ∈ filledTriangle t.1 t.2.1 t.2.2 := by
    intro p
    refine ⟨fun hp => exists_mem_filledTriangle hncol hturn hcov hp, ?_⟩
    rintro ⟨t, ht, hpt⟩
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (hmem t).mp ht
    exact convexHull_mono (Set.insert_subset_iff.mpr ⟨h1, Set.insert_subset_iff.mpr
      ⟨h2, Set.singleton_subset_iff.mpr h3⟩⟩) hpt
  have h7 : ∀ t1 ∈ tris, ∀ t2 ∈ tris, t1 ≠ t2 →
      Disjoint (filledTriangle t1.1 t1.2.1 t1.2.2) (filledTriangle t2.1 t2.2.1 t2.2.2) ∨
      (∃ v, filledTriangle t1.1 t1.2.1 t1.2.2 ∩ filledTriangle t2.1 t2.2.1 t2.2.2 = {v} ∧
        (v = t1.1 ∨ v = t1.2.1 ∨ v = t1.2.2) ∧ (v = t2.1 ∨ v = t2.2.1 ∨ v = t2.2.2)) ∨
      (∃ u v, isTriangleEdge t1.1 t1.2.1 t1.2.2 u v ∧ isTriangleEdge t2.1 t2.2.1 t2.2.2 u v ∧
        filledTriangle t1.1 t1.2.1 t1.2.2 ∩ filledTriangle t2.1 t2.2.1 t2.2.2 =
          segment ℝ u v) := by
    intro t1 ht1 t2 ht2 hne
    obtain ⟨hP1, a1, a2, -⟩ := (hmem t1).mp ht1
    obtain ⟨hP2, b1, b2, -⟩ := (hmem t2).mp ht2
    obtain ⟨o1, ρ1, e1, hle1, -⟩ := hdata t1 ht1
    obtain ⟨o2, ρ2, e2, hle2, heq2⟩ := hdata t2 ht2
    exact inter_filledTriangle_cases hP1 hP2 e1 e2 hle1 hle2 heq2 fun h =>
      hne (eq_of_lex_sorted a1 a2 b1 b2 h)
  refine ⟨tris, ⟨fun t ht => ((hmem t).mp ht).1, fun p hp => ?_, fun t ht => ?_, h4,
    fun t1 ht1 t2 ht2 hne => ?_, h6, h7, ?_⟩, fun t ht => ((hmem t).mp ht).2.2.2⟩
  · obtain ⟨t, ht, hpt⟩ := (h4 p).mp (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))
    exact ⟨t, ht, h6 t ht p hp hpt⟩
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := (hmem t).mp ht
    obtain ⟨d12, d13, d23⟩ := hdist t ht
    exact ⟨d12, d13, d23, hturn _ h1 _ h2 _ h3 d12 d13 d23⟩
  · apply disjoint_interior_of_inter
    rcases h7 t1 ht1 t2 ht2 hne with h | ⟨v, hv, -⟩ | ⟨u, v, -, -, huv⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv⟩)
    · exact Or.inr (Or.inr ⟨u, v, huv⟩)
  · intro t ht u v huv p hp hpuv
    obtain ⟨o, ρ, ⟨e1, e2, e3⟩, hle, -⟩ := hdata t ht
    obtain ⟨hu, hv⟩ := mem_of_isTriangleEdge huv
    have hou : sqDist o u = ρ := by rcases hu with rfl | rfl | rfl <;> assumption
    have hov : sqDist o v = ρ := by rcases hv with rfl | rfl | rfl <;> assumption
    have := mem_of_mem_convexHull_of_le (V := {u, v}) (o := o) (ρ := ρ) (by simp [hou, hov])
      (by simpa [convexHull_pair] using hpuv) (hle p hp)
    simpa using this

-- `hcard` and `hn` belong to the wanted statement; the proof does not need them.
set_option linter.unusedVariables false in
open Classical in
/-- **A finite planar point set in general position has a Delaunay triangulation.**
Let `P` be a set of `n ≥ 3` points in the plane, not all on one line. Suppose that no
three distinct points of `P` are collinear and no four distinct points of `P` are
cocircular. Then `P` has a triangulation in which the open circumdisk of every triangle
contains no point of `P`.

Source: D. M. Mount, CMSC 754: Computational Geometry, Spring 2020,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf,
Lecture 12, p. 75 (Voronoi dual and circumcircle property); Lecture 13, p. 80
(no four sites cocircular). The statement also assumes no three collinear sites.

Source: Geometric Algorithms, Utrecht University, 2023, “Delaunay triangulations”,
https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides9.pdf, slide 22
(further reading). -/
@[nolint unusedArguments] -- `hncol` already forces at least three points
public theorem exists_delaunayTriangulation (pts : List (ℝ × ℝ)) (n : ℕ)
    (hcard : pts.toFinset.card = n) (hn : 3 ≤ n)
    (hncol : ¬ Collinear ℝ (↑pts.toFinset : Set (ℝ × ℝ)))
    (hgen3 : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (hgen4 : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      ∀ d ∈ pts.toFinset, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ cocircular a b c d) :
    let P := pts.toFinset
    ∃ tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      isTriangulation P tris ∧ isDelaunay P tris :=
  exists_isTriangulation_and_isDelaunay _ hncol hgen3 hgen4

end Cslib.Algorithms.Lean.Geometry
