/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.VoronoiDiagram
public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Two characterizations of the Voronoi diagram

* **The projected upper envelope.** For a site `p = (a, b)` of the plane, the plane
  `z = 2ax + 2by - (a² + b²)` is tangent to the paraboloid `z = x² + y²` above `p`, and the
  vertical distance from `(x, y, x² + y²)` down to it is `‖q - p‖²` for `q = (x, y)`. So the
  tangent planes of the sites are met, along a downward vertical ray, in increasing order of the
  distance from `q`, and the faces, edges and vertices of their upper envelope project onto the
  cells, open edges and vertices of the Voronoi diagram
  (`voronoiDiagram_eq_projection_upperEnvelope`).
* **Empty circles.** The largest circle centred at `q` with no site inside has radius
  `min_k ‖q - p_k‖`. It passes through at least three sites exactly at the Voronoi vertices, and
  through exactly two sites `p_i`, `p_j` exactly on the relative interior of their edge
  (`voronoi_emptyCircle`).

## Implementation notes

* **The tangent planes.** The plane of `p` is the function `q ↦ 2 ⟪p, q⟫ - ‖p‖²`
  (`liftedPlane`), and the upper envelope is the pointwise maximum of these functions over the
  sites (`liftedEnvelope`).
* **The boundary complex.** The face of the envelope on the plane of `sites i` is the part of its
  graph where that plane attains the maximum. Its edges are where exactly two planes attain it,
  and its vertices are where at least three do; the first result identifies their projections
  with `voronoiDiagram`, `voronoiEdge` and `voronoiVertices`.
* **Relative interiors of edges.** A nonempty open edge `E` lies in the bisector of its two sites
  and is open there, so it is open in the affine span of its closure. Conversely, a point of the
  closed edge outside `E` has a third nearest site `p_k`. For a point `e` of `E`, moving from that
  point away from `e` along the edge brings `p_k` strictly nearer than `p_i`, since
  `‖z - p_i‖² - ‖z - p_k‖²` is affine in `z`, zero at the point and negative at `e`. So the point
  is not in the relative interior of the closed edge (`intrinsicInterior_voronoiClosedEdge`).

## References

* D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
  Spring 2020, Lecture 11, p. 69 (the empty circle properties of edges and vertices), Lecture 12,
  p. 76 (the converse for edges, in the proof of the empty circle property of the Delaunay
  triangulation), and Lecture 35, pp. 209–210 (the vertical distance to the tangent plane, the
  lemma on the order of the planes along a vertical ray and the theorem identifying the Voronoi
  diagram with the projection of their upper envelope).
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

-- The plane `z = 2ax + 2by - (a² + b²)` tangent to the paraboloid `z = x² + y²` above
-- `p = (a, b)`, as a function of `q = (x, y)`.
@[nolint docBlame]
noncomputable def liftedPlane (p q : Plane) : ℝ :=
  2 * ⟪p, q⟫ - ‖p‖ ^ 2

-- The upper envelope of the tangent planes of the sites, as a function of `q`.
@[nolint docBlame]
noncomputable def liftedEnvelope {n : ℕ} (sites : Fin n ↪ Plane) (q : Plane) : ℝ :=
  ⨆ k, liftedPlane (sites k) q

variable {n : ℕ} {sites : Fin n ↪ Plane} {hn : 2 ≤ n}

-- The vertical distance from the lifted point down to a tangent plane.
private theorem norm_sq_sub_tangentPlane (p q : Plane) :
    ‖q‖ ^ 2 - liftedPlane p q = ‖q - p‖ ^ 2 := by
  rw [liftedPlane, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm p q]
  ring

private theorem tangentPlane_eq (p q : Plane) : liftedPlane p q = ‖q‖ ^ 2 - dist q p ^ 2 := by
  rw [dist_eq_norm, ← norm_sq_sub_tangentPlane p q]
  ring

-- Along a downward vertical ray, a higher tangent plane belongs to a nearer site.
private theorem tangentPlane_le_iff (q : Plane) (i j : Fin n) :
    liftedPlane (sites j) q ≤ liftedPlane (sites i) q ↔
      dist q (sites i) ≤ dist q (sites j) := by
  rw [tangentPlane_eq, tangentPlane_eq, sub_le_sub_iff_left, sq_le_sq₀ dist_nonneg dist_nonneg]

-- The planes attaining the upper envelope at `q` are those of the nearest sites.
private theorem tangentPlane_eq_upperEnvelope_iff (q : Plane) (i : Fin n) :
    liftedPlane (sites i) q = liftedEnvelope sites q ↔ q ∈ voronoiDiagram sites hn i := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [mem_voronoiDiagram_iff, liftedEnvelope]
  have hb : BddAbove (Set.range fun k => liftedPlane (sites k) q) := Finite.bddAbove_range _
  constructor
  · intro h j
    rw [← tangentPlane_le_iff, h]
    exact le_ciSup hb j
  · intro h
    refine le_antisymm (le_ciSup hb i) (ciSup_le fun j => ?_)
    exact (tangentPlane_le_iff q i j).2 (h j)

private theorem setOf_tangentPlane_eq_upperEnvelope (q : Plane) :
    {k | liftedPlane (sites k) q = liftedEnvelope sites q} =
      {k | q ∈ voronoiDiagram sites hn k} := by
  ext k
  exact tangentPlane_eq_upperEnvelope_iff (hn := hn) q k

-- Exactly the sites `i` and `j` are nearest to `q`.
private theorem setOf_mem_voronoiDiagram_eq_pair_iff {q : Plane} {i j : Fin n} (hij : i ≠ j) :
    {k | q ∈ voronoiDiagram sites hn k} = {i, j} ↔
      dist q (sites i) = dist q (sites j) ∧
        ∀ k, k ≠ i → k ≠ j → dist q (sites i) < dist q (sites k) := by
  simp only [Set.ext_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    mem_voronoiDiagram_iff]
  constructor
  · intro h
    have hi := (h i).mpr (Or.inl rfl)
    have hj := (h j).mpr (Or.inr rfl)
    refine ⟨le_antisymm (hi j) (hj i), fun k hki hkj => (hi k).lt_of_ne ?_⟩
    intro heq
    exact (h k).not.mpr (not_or.mpr ⟨hki, hkj⟩) fun l => heq ▸ hi l
  · rintro ⟨heq, hlt⟩ k
    have hi : ∀ l, dist q (sites i) ≤ dist q (sites l) := by
      intro l
      by_cases hli : l = i
      · simp [hli]
      by_cases hlj : l = j
      · simp [hlj, heq]
      exact (hlt l hli hlj).le
    constructor
    · intro hk
      by_contra! h
      exact (hlt k h.1 h.2).not_ge (hk i)
    · rintro (rfl | rfl)
      · exact hi
      · rw [← heq]
        exact hi

/-- **Voronoi diagram as a projected upper envelope.** Let $P$ be a set of $n \ge 2$ distinct
points $p_1, \dots, p_n$ in $\mathbb{R}^2$. For $p = (a, b) \in P$ let $h(p)$ be the plane
$z = 2ax + 2by - (a^2 + b^2)$ tangent to the paraboloid $z = x^2 + y^2$ above $p$, and write
$h_p(q) = 2ax + 2by - (a^2 + b^2)$ for its height above $q = (x, y)$. Then:

* for every point $p$ and every point $q = (x, y)$ of the plane, the vertical distance
  $x^2 + y^2 - h_p(q)$ from $(x, y, x^2 + y^2)$ down to $h(p)$ is $\|q - p\|^2$;
* a downward vertical ray from that point meets the planes $h(p)$ in increasing order of the
  distance from $q$ to $p$: $h_{p_j}(q) \le h_{p_i}(q)$ exactly when
  $\|q - p_i\| \le \|q - p_j\|$;
* the vertical projection to the $xy$-plane of the boundary complex of the upper envelope
  $U(q) = \max_k h_{p_k}(q)$ of the planes is the Voronoi diagram $\mathrm{Vor}(P)$: the face of
  $U$ on $h(p_i)$, where $h_{p_i}(q) = U(q)$, projects onto the closed cell $V(p_i)$ of the points
  at least as close to $p_i$ as to every site; the edge of $U$ between its faces on $h(p_i)$ and
  $h(p_j)$, $i \ne j$, where exactly these two planes attain $U(q)$, projects onto the open
  Voronoi edge of the points whose nearest sites are exactly $p_i$ and $p_j$; and the vertices of
  $U$, where at least three planes attain $U(q)$, project onto the Voronoi vertices, the points
  with at least three nearest sites.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
Spring 2020, Lecture 35, pp. 209–210: the vertical distance to $h(p)$, the lemma on the order of
the planes along a vertical ray, and the theorem identifying $\mathrm{Vor}(P)$ with the
projection of the boundary complex of their upper envelope. -/
theorem voronoiDiagram_eq_projection_upperEnvelope :
    (∀ p q : Plane, ‖q‖ ^ 2 - liftedPlane p q = ‖q - p‖ ^ 2) ∧
    (∀ (q : Plane) (i j : Fin n), liftedPlane (sites j) q ≤ liftedPlane (sites i) q ↔
      dist q (sites i) ≤ dist q (sites j)) ∧
    (∀ i, {q | liftedPlane (sites i) q = liftedEnvelope sites q} = voronoiDiagram sites hn i) ∧
    (∀ i j, {q | i ≠ j ∧ {k | liftedPlane (sites k) q = liftedEnvelope sites q} = {i, j}} =
      voronoiEdge sites hn i j) ∧
    {q | 3 ≤ {k | liftedPlane (sites k) q = liftedEnvelope sites q}.ncard} =
      voronoiVertices sites hn := by
  refine ⟨norm_sq_sub_tangentPlane, tangentPlane_le_iff, fun i => ?_, fun i j => ?_, ?_⟩
  · ext q
    exact tangentPlane_eq_upperEnvelope_iff q i
  · ext q
    rw [mem_ofPred_eq, setOf_tangentPlane_eq_upperEnvelope (hn := hn), mem_voronoiEdge_iff]
    exact and_congr_right setOf_mem_voronoiDiagram_eq_pair_iff
  · ext q
    rw [mem_ofPred_eq, setOf_tangentPlane_eq_upperEnvelope (hn := hn), mem_voronoiVertices_iff,
      Nat.succ_le_iff, Set.two_lt_ncard_iff (Set.toFinite _)]
    simp only [mem_ofPred_eq]

/-! ### Empty circles -/

-- The radius `min_k ‖q - p_k‖` of the largest circle centred at `q` with no site in its interior.
@[nolint docBlame]
noncomputable def emptyCircleRadius {n : ℕ} (sites : Fin n ↪ Plane) (q : Plane) : ℝ :=
  ⨅ k, dist q (sites k)

private theorem emptyCircleRadius_le (q : Plane) (k : Fin n) :
    emptyCircleRadius sites q ≤ dist q (sites k) :=
  ciInf_le (Finite.bddBelow_range _) k

private theorem le_emptyCircleRadius_iff (hn : 2 ≤ n) {q : Plane} {ρ : ℝ} :
    ρ ≤ emptyCircleRadius sites q ↔ ∀ k, ρ ≤ dist q (sites k) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact le_ciInf_iff (Finite.bddBelow_range _)

-- No site lies inside the circle, and its radius is the largest with this property.
private theorem isGreatest_emptyCircleRadius (hn : 2 ≤ n) (q : Plane) :
    IsGreatest {ρ : ℝ | ∀ k, sites k ∉ Metric.ball q ρ} (emptyCircleRadius sites q) := by
  refine ⟨fun k h => ?_, fun ρ hρ => (le_emptyCircleRadius_iff hn).2 fun k => ?_⟩
  · rw [Metric.mem_ball, dist_comm] at h
    exact (emptyCircleRadius_le q k).not_gt h
  · have h := hρ k
    rw [Metric.mem_ball, dist_comm, not_lt] at h
    exact h

-- The circle passes through exactly the nearest sites.
private theorem mem_sphere_emptyCircleRadius_iff (q : Plane) (k : Fin n) :
    sites k ∈ Metric.sphere q (emptyCircleRadius sites q) ↔ q ∈ voronoiDiagram sites hn k := by
  rw [Metric.mem_sphere, dist_comm, mem_voronoiDiagram_iff]
  constructor
  · intro h j
    rw [h]
    exact emptyCircleRadius_le q j
  · intro h
    exact le_antisymm ((le_emptyCircleRadius_iff hn).2 h) (emptyCircleRadius_le q k)

private theorem setOf_mem_sphere_emptyCircleRadius (q : Plane) :
    {k | sites k ∈ Metric.sphere q (emptyCircleRadius sites q)} =
      {k | q ∈ voronoiDiagram sites hn k} := by
  ext k
  exact mem_sphere_emptyCircleRadius_iff (hn := hn) q k

private theorem sq_dist_sub_sq_dist (x a b : Plane) :
    dist x a ^ 2 - dist x b ^ 2 = 2 * ⟪b - a, x⟫ - (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
  rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq (x - a),
    ← real_inner_self_eq_norm_sq (x - b), ← real_inner_self_eq_norm_sq a,
    ← real_inner_self_eq_norm_sq b]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm x a, real_inner_comm x b]
  ring

-- An open Voronoi edge is the relative interior of the closed edge.
private theorem intrinsicInterior_voronoiClosedEdge (i j : Fin n) :
    intrinsicInterior ℝ (voronoiClosedEdge sites hn i j) = voronoiEdge sites hn i j := by
  rcases (voronoiEdge sites hn i j).eq_empty_or_nonempty with hE | hE
  · rw [voronoiClosedEdge_eq_closure, hE, closure_empty, intrinsicInterior_empty]
  obtain ⟨e, he⟩ := hE
  have hij := (mem_voronoiEdge_iff.mp he).1
  have hCeq := voronoiClosedEdge_eq_inter ⟨e, he⟩
  have hEC : voronoiEdge sites hn i j ⊆ voronoiClosedEdge sites hn i j := by
    rw [voronoiClosedEdge_eq_closure]
    exact subset_closure
  have hSeqd : ∀ x ∈ affineSpan ℝ (voronoiClosedEdge sites hn i j),
      dist x (sites i) = dist x (sites j) := by
    have hle : affineSpan ℝ (voronoiClosedEdge sites hn i j) ≤
        AffineSubspace.perpBisector (sites i) (sites j) := by
      refine affineSpan_le.mpr fun y hy => AffineSubspace.mem_perpBisector_iff_dist_eq.mpr ?_
      rw [hCeq] at hy
      exact le_antisymm (mem_voronoiDiagram_iff.mp hy.1 j) (mem_voronoiDiagram_iff.mp hy.2 i)
    exact fun x hx => AffineSubspace.mem_perpBisector_iff_dist_eq.mp (hle hx)
  apply Subset.antisymm
  · intro q hq
    rw [mem_intrinsicInterior] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    have hyC : y ∈ ((↑) ⁻¹' voronoiClosedEdge sites hn i j :
        Set (affineSpan ℝ (voronoiClosedEdge sites hn i j))) := interior_subset hy
    have hyC' : (y : Plane) ∈ voronoiDiagram sites hn i ∩ voronoiDiagram sites hn j := by
      rw [← hCeq]
      exact hyC
    by_contra hyE
    have hyi := mem_voronoiDiagram_iff.mp hyC'.1
    have hyj := mem_voronoiDiagram_iff.mp hyC'.2
    obtain ⟨k, hki, hkj, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧ dist (y : Plane) (sites k) ≤
        dist (y : Plane) (sites i) := by
      by_contra! h
      exact hyE (mem_voronoiEdge_iff.mpr ⟨hij, le_antisymm (hyi j) (hyj i),
        fun k hki hkj => h k hki hkj⟩)
    have hyk : dist (y : Plane) (sites k) = dist (y : Plane) (sites i) := le_antisymm hk (hyi k)
    have hek := (mem_voronoiEdge_iff.mp he).2.2 k hki hkj
    set v : Plane := (y : Plane) - e with hv
    have hvdir : v ∈ (affineSpan ℝ (voronoiClosedEdge sites hn i j)).direction :=
      AffineSubspace.vsub_mem_direction y.2 (subset_affineSpan ℝ _ (hEC he))
    have hvne : v ≠ 0 := by
      intro h0
      apply hyE
      rw [hv, sub_eq_zero] at h0
      rw [h0]
      exact he
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    set t : ℝ := ε / (2 * ‖v‖) with ht
    have htpos : 0 < t := div_pos hε (by positivity)
    have hxS : t • v + (y : Plane) ∈ affineSpan ℝ (voronoiClosedEdge sites hn i j) :=
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hvdir) y.2
    have hxC : t • v + (y : Plane) ∈ voronoiClosedEdge sites hn i j := by
      have hmem : (⟨t • v + (y : Plane), hxS⟩ :
          affineSpan ℝ (voronoiClosedEdge sites hn i j)) ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg htpos.le, ht]
        field_simp
        linarith
      exact hball hmem
    have hxC' : t • v + (y : Plane) ∈ voronoiDiagram sites hn i ∩ voronoiDiagram sites hn j := by
      rw [← hCeq]
      exact hxC
    have hxk := mem_voronoiDiagram_iff.mp hxC'.1 k
    have g1 := sq_dist_sub_sq_dist (t • v + (y : Plane)) (sites i) (sites k)
    have g2 := sq_dist_sub_sq_dist (y : Plane) (sites i) (sites k)
    have g3 := sq_dist_sub_sq_dist e (sites i) (sites k)
    have hxk2 : dist (t • v + (y : Plane)) (sites i) ^ 2 ≤
        dist (t • v + (y : Plane)) (sites k) ^ 2 := by
      exact pow_le_pow_left₀ dist_nonneg hxk 2
    have hek2 : dist e (sites i) ^ 2 < dist e (sites k) ^ 2 := by
      exact pow_lt_pow_left₀ hek dist_nonneg two_ne_zero
    rw [inner_add_right, real_inner_smul_right, hv, inner_sub_right] at g1
    rw [hyk] at g2
    have hA : 0 < ⟪sites k - sites i, (y : Plane)⟫ - ⟪sites k - sites i, e⟫ := by linarith
    nlinarith [mul_pos htpos hA]
  · intro q hq
    rw [mem_intrinsicInterior]
    refine ⟨⟨q, subset_affineSpan ℝ _ (hEC hq)⟩, ?_, rfl⟩
    let W : Set Plane := ⋂ (k : Fin n) (_ : k ≠ i) (_ : k ≠ j),
      {x : Plane | dist x (sites i) < dist x (sites k)}
    have hmemW : ∀ x, x ∈ W ↔ ∀ k, k ≠ i → k ≠ j → dist x (sites i) < dist x (sites k) := by
      intro x
      simp only [W, mem_iInter, mem_ofPred_eq]
    have hWo : IsOpen W :=
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_id.dist continuous_const)
          (continuous_id.dist continuous_const)
    refine interior_maximal (t := (↑) ⁻¹' W) (fun x hx => ?_)
      (hWo.preimage continuous_subtype_val) ?_
    · exact hEC (mem_voronoiEdge_iff.mpr ⟨hij, hSeqd x x.2, (hmemW x).1 hx⟩)
    · exact (hmemW q).2 (mem_voronoiEdge_iff.mp hq).2.2

/-- **Empty circle property of Voronoi vertices and edges.** Let $P$ be a set of $n \ge 2$ distinct
sites $p_1, \dots, p_n$ in $\mathbb{R}^2$ and, for a point $q \in \mathbb{R}^2$, let $C_P(q)$ be
the largest circle centred at $q$ whose interior contains no site: its radius is
$r(q) = \min_k \|q - p_k\|$, the largest $\rho$ such that no site lies in the open disc of
radius $\rho$ around $q$. Then:

* $C_P(q)$ passes through exactly the sites $p_k$ whose closed Voronoi cells
  $V(p_k) = \{q' : \|q' - p_k\| \le \|q' - p_l\| \text{ for all } l\}$ contain $q$;
* $q$ is a vertex of $\mathrm{Vor}(P)$, a point with at least three nearest sites, if and only if
  $C_P(q)$ passes through at least three sites;
* $q$ lies in the relative interior of the edge of $\mathrm{Vor}(P)$ between the cells of $p_i$
  and $p_j$, the closure of the set of points whose nearest sites are exactly $p_i$ and $p_j$, if
  and only if $p_i \ne p_j$ and $C_P(q)$ passes through $p_i$ and $p_j$ and through no other site;
* in particular every Voronoi vertex is the centre of a circle through three sites with no site
  in its interior.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
Spring 2020: Lecture 11, p. 69 (the empty circle properties of the edges and vertices of the
Voronoi diagram), and Lecture 12, p. 76 (the proof of the empty circle property of the Delaunay
triangulation, which gives the converse for edges: the centre of an empty circle through $p_i$ and
$p_j$ lies on their Voronoi edge). The converse for vertices, the description of the sites on
$C_P(q)$ for every $q$, and the identification of the open edges with the relative interiors of
the closed edges are derived here. -/
theorem voronoi_emptyCircle (q : Plane) :
    IsGreatest {ρ : ℝ | ∀ k, sites k ∉ Metric.ball q ρ} (emptyCircleRadius sites q) ∧
    (∀ k, sites k ∈ Metric.sphere q (emptyCircleRadius sites q) ↔
      q ∈ voronoiDiagram sites hn k) ∧
    (q ∈ voronoiVertices sites hn ↔
      3 ≤ {k | sites k ∈ Metric.sphere q (emptyCircleRadius sites q)}.ncard) ∧
    (∀ i j, q ∈ intrinsicInterior ℝ (voronoiClosedEdge sites hn i j) ↔
      i ≠ j ∧ {k | sites k ∈ Metric.sphere q (emptyCircleRadius sites q)} = {i, j}) ∧
    (q ∈ voronoiVertices sites hn → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      sites a ∈ Metric.sphere q (emptyCircleRadius sites q) ∧
      sites b ∈ Metric.sphere q (emptyCircleRadius sites q) ∧
      sites c ∈ Metric.sphere q (emptyCircleRadius sites q) ∧
      ∀ k, sites k ∉ Metric.ball q (emptyCircleRadius sites q)) := by
  refine ⟨isGreatest_emptyCircleRadius hn q, mem_sphere_emptyCircleRadius_iff q, ?_,
    fun i j => ?_, fun hq => ?_⟩
  · rw [setOf_mem_sphere_emptyCircleRadius (hn := hn), mem_voronoiVertices_iff, Nat.succ_le_iff,
      Set.two_lt_ncard_iff (Set.toFinite _)]
    simp only [mem_ofPred_eq]
  · rw [intrinsicInterior_voronoiClosedEdge, setOf_mem_sphere_emptyCircleRadius (hn := hn),
      mem_voronoiEdge_iff]
    exact and_congr_right fun h => (setOf_mem_voronoiDiagram_eq_pair_iff h).symm
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := mem_voronoiVertices_iff.mp hq
    exact ⟨a, b, c, hab, hac, hbc, (mem_sphere_emptyCircleRadius_iff q a).2 ha,
      (mem_sphere_emptyCircleRadius_iff q b).2 hb, (mem_sphere_emptyCircleRadius_iff q c).2 hc,
      (isGreatest_emptyCircleRadius hn q).1⟩

end Cslib.Algorithms.Lean.Geometry
