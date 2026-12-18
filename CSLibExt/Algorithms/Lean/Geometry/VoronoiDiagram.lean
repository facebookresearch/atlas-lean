/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
# Voronoi diagrams

For at least two distinct planar sites, the Voronoi diagram is the family of closed cells,
one per site. A tie belongs to every minimizing site's cell. The open edge for a pair consists
of the points with exactly that pair of nearest sites; an empty such set is not an edge. Its
closure gives the closed edge. Three or more nearest sites define a vertex, with no general
position assumption.

The open cell `voronoiCell sites i` of a site consists of the points strictly closer to it than
to every other site, for any number of distinct sites. `closure_voronoiCell` shows that its
closure is the set of points at least as close to the site as to every site, so for at least
two sites the closures of the open cells are the closed cells
(`closure_voronoiCell_eq_voronoiDiagram`).

## References

* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 11, pp. 67–69, especially Figs. 58 and 60. The notes use strict cells and take their
  closures for the diagram; here the cells themselves are closed, and
  `closure_voronoiCell_eq_voronoiDiagram` relates the two.
-/

public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- **Closed Voronoi cells of a planar point set.** Let `sites` index `n ≥ 2` distinct sites in
the Euclidean plane. The diagram consists of the closed cells `Vᵢ = {q | dist q (sites i) ≤
dist q (sites j) for every j}`, including ties in every nearest site's cell. This definition
supplies only the cells: their half-plane form is `voronoiDiagram_eq_iInter`, and edges and
vertices are `voronoiEdge`, `voronoiClosedEdge` and `voronoiVertices`. No general position
assumption is made.

See David M. Mount, *CMSC 754: Computational Geometry*, Lecture 11, pp. 67–69, Figs. 58 and 60;
the notes start with strict cells and take their closures for the diagram. -/
def voronoiDiagram {n : ℕ} (sites : Fin n ↪ Plane) (_ : 2 ≤ n) : Fin n → Set Plane :=
  fun i => {q | ∀ j, dist q (sites i) ≤ dist q (sites j)}

variable {n : ℕ} {sites : Fin n ↪ Plane} {hn : 2 ≤ n} {q : Plane} {i j : Fin n}

/-- For `n ≥ 2` distinct planar sites, a point lies in the closed cell of `i` exactly when it is
at least as close to `sites i` as to every site. -/
theorem mem_voronoiDiagram_iff : q ∈ voronoiDiagram sites hn i ↔
    ∀ j, dist q (sites i) ≤ dist q (sites j) := Iff.rfl

/-- **Nearest-site indices.** For `n ≥ 2` distinct sites in the Euclidean plane, these are the
indices of all closed Voronoi cells containing `q`, without breaking ties. -/
noncomputable def voronoiNearestSites (sites : Fin n ↪ Plane) (hn : 2 ≤ n) (q : Plane) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => q ∈ voronoiDiagram sites hn i

/-- **Nearest-site membership.** For `n ≥ 2` distinct planar sites, index `i` is among the
nearest sites to `q` exactly when its closed cell contains `q`. -/
theorem mem_voronoiNearestSites_iff : i ∈ voronoiNearestSites sites hn q ↔
    q ∈ voronoiDiagram sites hn i := by
  classical
  simp [voronoiNearestSites]

/-- **Open Voronoi edge.** For `n ≥ 2` distinct planar sites, the open edge between the cells
of `i` and `j` consists of the points whose nearest sites are exactly `i` and `j`. If the indices
coincide or no point has precisely this pair of nearest sites, the set is empty and there is
no edge for that pair. The order of the pair does not matter. -/
def voronoiEdge (sites : Fin n ↪ Plane) (hn : 2 ≤ n) (i j : Fin n) : Set Plane :=
  {q | i ≠ j ∧ voronoiNearestSites sites hn q = {i, j}}

/-- **Closed Voronoi edge.** For `n ≥ 2` distinct planar sites, the closed edge for `i` and `j`
is the closure in the plane of their open edge. It includes the finite endpoints, if any,
and is empty if there is no open edge for the pair. -/
def voronoiClosedEdge (sites : Fin n ↪ Plane) (hn : 2 ≤ n) (i j : Fin n) : Set Plane :=
  closure (voronoiEdge sites hn i j)

/-- For `n ≥ 2` distinct planar sites, the closed edge of `i` and `j` is the topological
closure of their open edge. -/
theorem voronoiClosedEdge_eq_closure :
    voronoiClosedEdge sites hn i j = closure (voronoiEdge sites hn i j) := by rfl

/-- **Voronoi vertices.** For `n ≥ 2` distinct planar sites, the vertices are the points with
at least three nearest sites. This includes ties of four or more sites. -/
def voronoiVertices (sites : Fin n ↪ Plane) (hn : 2 ≤ n) : Set Plane :=
  {q | 3 ≤ (voronoiNearestSites sites hn q).card}

/-- **Vertex membership by incident cells.** For `n ≥ 2` distinct planar sites, a point is a
Voronoi vertex exactly when it belongs to the closed cells of three pairwise distinct indices. -/
theorem mem_voronoiVertices_iff : q ∈ voronoiVertices sites hn ↔
    ∃ a b c, q ∈ voronoiDiagram sites hn a ∧ q ∈ voronoiDiagram sites hn b ∧
      q ∈ voronoiDiagram sites hn c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  change 2 < (voronoiNearestSites sites hn q).card ↔ _
  rw [Finset.two_lt_card_iff]
  simp only [mem_voronoiNearestSites_iff]

/-- **Edge membership by distances.** For `n ≥ 2` distinct planar sites, a point belongs to
an open edge for `i` and `j` exactly when `i ≠ j`, the two distances are equal, and the distance
to every other site is strictly greater. -/
theorem mem_voronoiEdge_iff : q ∈ voronoiEdge sites hn i j ↔
    i ≠ j ∧ dist q (sites i) = dist q (sites j) ∧
      ∀ k, k ≠ i → k ≠ j → dist q (sites i) < dist q (sites k) := by
  simp only [voronoiEdge, mem_ofPred_eq, and_congr_right_iff]
  intro hij
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton,
    mem_voronoiNearestSites_iff, mem_voronoiDiagram_iff]
  constructor
  · intro h
    have hi := (h i).mpr (Or.inl rfl)
    have hj := (h j).mpr (Or.inr rfl)
    refine ⟨le_antisymm (hi j) (hj i), fun k hki hkj => (hi k).lt_of_ne ?_⟩
    intro heq
    exact (h k).not.mpr (not_or.mpr ⟨hki, hkj⟩) fun l => heq ▸ hi l
  · rintro ⟨heq, hlt⟩ k
    constructor
    · intro hk
      by_contra! h
      exact (hlt k h.1 h.2).not_ge (hk i)
    · have hi : ∀ l, dist q (sites i) ≤ dist q (sites l) := by
        intro l
        by_cases hli : l = i
        · simp [hli]
        by_cases hlj : l = j
        · simp [hlj, heq]
        exact (hlt l hli hlj).le
      rintro (rfl | rfl)
      · exact hi
      · rw [← heq]
        exact hi

-- Membership in an open edge by its nearest sites, as in the definition of `voronoiEdge`.
theorem mem_voronoiEdge_iff_voronoiNearestSites : q ∈ voronoiEdge sites hn i j ↔
    i ≠ j ∧ voronoiNearestSites sites hn q = {i, j} := Iff.rfl

-- The difference of the squared distances from `x` to `a` and to `b` is affine in `x`.
theorem sq_dist_sub_sq_dist (x a b : Plane) :
    dist x a ^ 2 - dist x b ^ 2 =
      2 * ⟪b - a, x⟫ - (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
  rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq (x - a),
    ← real_inner_self_eq_norm_sq (x - b), ← real_inner_self_eq_norm_sq a,
    ← real_inner_self_eq_norm_sq b]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm x a, real_inner_comm x b]
  ring

private theorem dist_le_iff_inner_le (x a b : Plane) :
    dist x a ≤ dist x b ↔ ⟪b - a, x⟫ ≤ (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2 := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, ← sub_nonpos, sq_dist_sub_sq_dist]
  constructor <;> intro h <;> linarith

private theorem dist_lt_iff_inner_lt (x a b : Plane) :
    dist x a < dist x b ↔ ⟪b - a, x⟫ < (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2 := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, ← sub_neg, sq_dist_sub_sq_dist]
  constructor <;> intro h <;> linarith

/-- **Voronoi cells as intersections of bisector half-planes.** For `n ≥ 2` distinct planar
sites, the closed cell of `i` is the intersection over `j ≠ i` of the closed half-planes
`⟪sites j - sites i, q⟫ ≤ (‖sites j‖² - ‖sites i‖²) / 2`. -/
theorem voronoiDiagram_eq_iInter : voronoiDiagram sites hn i =
    ⋂ (j : Fin n) (_ : j ≠ i),
      {q : Plane | ⟪sites j - sites i, q⟫ ≤ (‖sites j‖ ^ 2 - ‖sites i‖ ^ 2) / 2} := by
  ext q
  simp only [mem_voronoiDiagram_iff, mem_iInter, mem_ofPred_eq, ← dist_le_iff_inner_le]
  exact ⟨fun h j _ => h j, fun h j => if hji : j = i then hji ▸ le_rfl else h j hji⟩

/-- **Convexity of the cells.** For `n ≥ 2` distinct planar sites, every closed Voronoi cell
is convex. -/
theorem convex_voronoiDiagram : Convex ℝ (voronoiDiagram sites hn i) := by
  rw [voronoiDiagram_eq_iInter]
  exact convex_iInter₂ fun j _ => convex_halfSpace_le (innerₛₗ ℝ (sites j - sites i)).isLinear _

/-- **Closedness of the cells.** For `n ≥ 2` distinct planar sites, every Voronoi cell is closed
in the plane. -/
theorem isClosed_voronoiDiagram : IsClosed (voronoiDiagram sites hn i) := by
  rw [show voronoiDiagram sites hn i = ⋂ j, {q | dist q (sites i) ≤ dist q (sites j)} by
    ext q; simp [mem_voronoiDiagram_iff]]
  exact isClosed_iInter fun _ => isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)

/-- **Voronoi cells cover the plane.** For `n ≥ 2` distinct planar sites, each point belongs to
some closed Voronoi cell. Overlaps are allowed. -/
theorem iUnion_voronoiDiagram : ⋃ i, voronoiDiagram sites hn i = univ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply eq_univ_of_forall
  intro q
  obtain ⟨i, hi⟩ := Finite.exists_min (fun j => dist q (sites j))
  exact mem_iUnion.mpr ⟨i, mem_voronoiDiagram_iff.mpr hi⟩

/-- **Open Voronoi cells of a planar point set.** Let `sites` index `n` distinct sites in the
Euclidean plane. The open cell of `i` is the set `{q | dist q (sites i) < dist q (sites j) for
every j ≠ i}` of the points strictly closer to `sites i` than to every other site.

Source: David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 11, p. 67, the Voronoi cell `V_P(p_i)` in `ℝ^d`, here for `d = 2`; the notes take the
closures of these cells for the Voronoi diagram `Vor(P)`. -/
def voronoiCell (sites : Fin n ↪ Plane) (i : Fin n) : Set Plane :=
  {q | ∀ j, j ≠ i → dist q (sites i) < dist q (sites j)}

/-- For `n` distinct planar sites, a point lies in the open cell of `i` exactly when it is
strictly closer to `sites i` than to every other site.

Source: David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 11, p. 67, the definition of the Voronoi cell `V_P(p_i)`. -/
theorem mem_voronoiCell_iff : q ∈ voronoiCell sites i ↔
    ∀ j, j ≠ i → dist q (sites i) < dist q (sites j) := Iff.rfl

/-- **Closure of an open Voronoi cell.** For `n` distinct planar sites, the closure of the open
cell of `i` is the set `{q | dist q (sites i) ≤ dist q (sites j) for every j}` of the points at
least as close to `sites i` as to every site.

Source: derived here. David M. Mount, *CMSC 754: Computational Geometry*, University of
Maryland, Spring 2020, Lecture 11, p. 67, takes the closures of the cells for the Voronoi
diagram. -/
theorem closure_voronoiCell :
    closure (voronoiCell sites i) = {q | ∀ j, dist q (sites i) ≤ dist q (sites j)} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx => ?_) ?_
    · rw [mem_ofPred_eq]
      intro j
      by_cases hji : j = i
      · rw [hji]
      · exact (mem_voronoiCell_iff.mp hx j hji).le
    · rw [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)
  · intro q hq
    rw [mem_ofPred_eq] at hq
    have hseg : openSegment ℝ q (sites i) ⊆ voronoiCell sites i := by
      rw [openSegment_subset_iff]
      intro a b ha hb hab
      refine mem_voronoiCell_iff.mpr fun j hji => ?_
      rw [dist_lt_iff_inner_lt, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hqj := (dist_le_iff_inner_le q (sites i) (sites j)).mp (hq j)
      have hij := (dist_lt_iff_inner_lt (sites i) (sites i) (sites j)).mp (by
        rw [dist_self]
        exact dist_pos.mpr (sites.injective.ne hji).symm)
      nlinarith [mul_le_mul_of_nonneg_left hqj ha.le, mul_lt_mul_of_pos_left hij hb]
    exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ q (sites i)))

/-- **The Voronoi diagram from the open cells.** For `n ≥ 2` distinct planar sites, the closure
of the open cell of each `i` is its closed cell `{q | dist q (sites i) ≤ dist q (sites j) for
every j}`, so the family of closed cells is the family of the closures of the open cells.

Source: derived here. David M. Mount, *CMSC 754: Computational Geometry*, University of
Maryland, Spring 2020, Lecture 11, p. 67, defines the Voronoi diagram `Vor(P)` from the
closures of the cells. -/
theorem closure_voronoiCell_eq_voronoiDiagram (hn : 2 ≤ n) :
    closure (voronoiCell sites i) = voronoiDiagram sites hn i :=
  closure_voronoiCell

/- The same strict inequalities describe the open part of the edge in its bisector. -/
private theorem voronoiEdge_eq_inter (hij : i ≠ j) :
    voronoiEdge sites hn i j = (AffineSubspace.perpBisector (sites i) (sites j) : Set Plane) ∩
      ⋂ k : {k : Fin n // k ≠ i ∧ k ≠ j}, {q | dist q (sites i) < dist q (sites k)} := by
  apply Set.ext
  intro q
  rw [mem_inter_iff, mem_voronoiEdge_iff, and_iff_right hij, SetLike.mem_coe,
    AffineSubspace.mem_perpBisector_iff_dist_eq]
  simp only [mem_iInter, mem_ofPred_eq]
  apply and_congr_right
  intro _
  exact ⟨fun h k => h k k.2.1 k.2.2, fun h k hki hkj => h ⟨k, hki, hkj⟩⟩

/-- **Relative openness of Voronoi edges.** For `n ≥ 2` distinct planar sites and distinct
indices `i` and `j`, their open edge is open in the perpendicular bisector of the two sites,
with the topology inherited from the plane. -/
theorem isOpen_voronoiEdge_preimage_perpBisector (hij : i ≠ j) :
    IsOpen ((↑) ⁻¹' voronoiEdge sites hn i j :
      Set (AffineSubspace.perpBisector (sites i) (sites j))) := by
  rw [voronoiEdge_eq_inter hij, preimage_inter]
  have h : ((↑) ⁻¹' (AffineSubspace.perpBisector (sites i) (sites j) : Set Plane) :
      Set (AffineSubspace.perpBisector (sites i) (sites j))) = univ := by
    exact eq_univ_of_forall fun x => x.property
  rw [h, univ_inter]
  apply IsOpen.preimage continuous_subtype_val
  apply isOpen_iInter_of_finite
  exact fun _ => isOpen_lt (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)

/-- **Convexity of Voronoi edges.** For `n ≥ 2` distinct planar sites, the open edge for each
pair of indices is convex (including when it is empty). -/
theorem convex_voronoiEdge : Convex ℝ (voronoiEdge sites hn i j) := by
  by_cases hij : i = j
  · have h : voronoiEdge sites hn i j = ∅ := by ext q; simp [mem_voronoiEdge_iff, hij]
    rw [h]
    exact convex_empty
  rw [voronoiEdge_eq_inter hij]
  refine (AffineSubspace.convex _).inter (convex_iInter fun k => ?_)
  simp_rw [dist_lt_iff_inner_lt]
  exact convex_halfSpace_lt (innerₛₗ ℝ (sites k - sites i)).isLinear _

/-- **Open Voronoi edges are connected components of the two-site tie locus.** For `n ≥ 2`
distinct planar sites and a point `q` on the open edge for `i` and `j`, that edge is the
connected component of `q` in the set of points with exactly two nearest sites. -/
theorem connectedComponentIn_voronoiNearestSites_card_eq_two
    (hq : q ∈ voronoiEdge sites hn i j) :
    connectedComponentIn {x | (voronoiNearestSites sites hn x).card = 2} q =
      voronoiEdge sites hn i j := by
  have hij := (mem_voronoiEdge_iff.mp hq).1
  let T : Set Plane := {x | (voronoiNearestSites sites hn x).card = 2}
  let E := voronoiEdge sites hn i j
  let A := voronoiDiagram sites hn i ∩ voronoiDiagram sites hn j
  let B := ⋃ k : {k : Fin n // k ≠ i ∧ k ≠ j}, voronoiDiagram sites hn k
  have hA : IsClosed A := isClosed_voronoiDiagram.inter isClosed_voronoiDiagram
  have hB : IsClosed B := isClosed_iUnion_of_finite fun _ => isClosed_voronoiDiagram
  have hE : E = T ∩ A := by
    ext x
    change (i ≠ j ∧ voronoiNearestSites sites hn x = {i, j}) ↔
      (voronoiNearestSites sites hn x).card = 2 ∧ x ∈ voronoiDiagram sites hn i ∧
        x ∈ voronoiDiagram sites hn j
    constructor
    · rintro ⟨_, h⟩
      simp [h, Finset.card_pair hij, ← mem_voronoiNearestSites_iff]
    · rintro ⟨hc, hi, hj⟩
      refine ⟨hij, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_voronoiNearestSites_iff.mpr hi
        · obtain rfl := Finset.mem_singleton.mp hk
          exact mem_voronoiNearestSites_iff.mpr hj
      · rw [hc, Finset.card_pair hij]
  have hB_iff {x : Plane} : x ∈ B ↔ ∃ k, k ≠ i ∧ k ≠ j ∧ x ∈ voronoiDiagram sites hn k := by
    simp only [B, mem_iUnion, Subtype.exists, exists_prop, and_assoc]
  have hAB : T ∩ (A ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hT, hxa, hxb⟩
    have hxE : x ∈ E := hE.symm ▸ ⟨hT, hxa⟩
    obtain ⟨k, hki, hkj, hk⟩ := hB_iff.mp hxb
    exact ((mem_voronoiEdge_iff.mp hxE).2.2 k hki hkj).not_ge (mem_voronoiDiagram_iff.mp hk i)
  have hcover : T ⊆ A ∪ B := by
    intro x hx
    by_cases hxb : x ∈ B
    · exact Or.inr hxb
    · have hsub : voronoiNearestSites sites hn x ⊆ {i, j} := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hk'
        exact hxb (hB_iff.mpr ⟨k, hk'.1, hk'.2, mem_voronoiNearestSites_iff.mp hk⟩)
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hij, show (voronoiNearestSites sites hn x).card = 2 from hx])
      exact Or.inl ⟨mem_voronoiNearestSites_iff.mp (by simp [heq]),
        mem_voronoiNearestSites_iff.mp (by simp [heq])⟩
  have hcT : connectedComponentIn T q ⊆ T := connectedComponentIn_subset T q
  have hqA : q ∈ A := (hE ▸ hq : q ∈ T ∩ A).2
  have hqT : q ∈ T := (hE ▸ hq : q ∈ T ∩ A).1
  have hcA : connectedComponentIn T q ⊆ A := by
    intro x hx
    by_contra hxa
    have hxb := (hcover (hcT hx)).resolve_left hxa
    obtain ⟨y, hyc, hy⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn A B
      hA hB (hcT.trans hcover) ⟨q, mem_connectedComponentIn hqT, hqA⟩ ⟨x, hx, hxb⟩
    have hy' : y ∈ T ∩ (A ∩ B) := ⟨hcT hyc, hy⟩
    rw [hAB] at hy'
    exact hy'
  change connectedComponentIn T q = E
  apply Subset.antisymm
  · rw [hE]
    exact subset_inter hcT hcA
  · apply convex_voronoiEdge.isPreconnected.subset_connectedComponentIn hq
    change E ⊆ T
    rw [hE]
    exact inter_subset_left

/-- **Closure of a nonempty Voronoi edge.** For `n ≥ 2` distinct planar sites, if the pair
`i`, `j` has a nonempty open edge, its closure is the intersection of their two closed cells.
The nonemptiness hypothesis excludes pairs whose cells meet only at a vertex. -/
theorem voronoiClosedEdge_eq_inter (he : (voronoiEdge sites hn i j).Nonempty) :
    voronoiClosedEdge sites hn i j = voronoiDiagram sites hn i ∩ voronoiDiagram sites hn j := by
  obtain ⟨y, hy⟩ := he
  obtain ⟨hij, hyEq, hyLt⟩ := mem_voronoiEdge_iff.mp hy
  rw [voronoiClosedEdge_eq_closure]
  apply Subset.antisymm
  · refine closure_minimal (fun x hx => ?_) (isClosed_voronoiDiagram.inter isClosed_voronoiDiagram)
    obtain ⟨_, heq, hlt⟩ := mem_voronoiEdge_iff.mp hx
    have hi : ∀ k, dist x (sites i) ≤ dist x (sites k) := by
      intro k
      by_cases hki : k = i
      · simp [hki]
      by_cases hkj : k = j
      · simp [hkj, heq]
      exact (hlt k hki hkj).le
    exact ⟨mem_voronoiDiagram_iff.mpr hi, mem_voronoiDiagram_iff.mpr (by simpa only [← heq])⟩
  · rintro x ⟨hxi, hxj⟩
    have hxi := mem_voronoiDiagram_iff.mp hxi
    have hxj := mem_voronoiDiagram_iff.mp hxj
    have hseg : openSegment ℝ x y ⊆ voronoiEdge sites hn i j := by
      rw [openSegment_subset_iff]
      intro a b ha hb hab
      refine mem_voronoiEdge_iff.mpr ⟨hij, ?_, fun k hki hkj => ?_⟩
      · rw [← AffineSubspace.mem_perpBisector_iff_dist_eq]
        exact (AffineSubspace.convex _)
          (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (le_antisymm (hxi j) (hxj i)))
          (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hyEq) ha.le hb.le hab
      · rw [dist_lt_iff_inner_lt, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hxk := (dist_le_iff_inner_le x (sites i) (sites k)).mp (hxi k)
        have hyk := (dist_lt_iff_inner_lt y (sites i) (sites k)).mp (hyLt k hki hkj)
        nlinarith [mul_le_mul_of_nonneg_left hxk ha.le, mul_lt_mul_of_pos_left hyk hb]
    exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x y))

/-- **Finite endpoints of an open Voronoi edge are vertices.** For `n ≥ 2` distinct planar
sites, every point added by closing a pair's open edge belongs to at least three cells. -/
theorem voronoiClosedEdge_sdiff_subset_vertices :
    voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j ⊆ voronoiVertices sites hn := by
  rintro q ⟨hq, hnot⟩
  have he : (voronoiEdge sites hn i j).Nonempty := by
    by_contra! h
    rw [voronoiClosedEdge_eq_closure, h, closure_empty] at hq
    exact hq
  have hne := he
  obtain ⟨x, hx⟩ := hne
  have hij := (mem_voronoiEdge_iff.mp hx).1
  rw [voronoiClosedEdge_eq_inter he] at hq
  obtain ⟨hi, hj⟩ := hq
  have hqi := mem_voronoiDiagram_iff.mp hi
  have hqj := mem_voronoiDiagram_iff.mp hj
  have hEq := le_antisymm (hqi j) (hqj i)
  have hnot' : ¬ ∀ k, k ≠ i → k ≠ j → dist q (sites i) < dist q (sites k) :=
    fun h => hnot (mem_voronoiEdge_iff.mpr ⟨hij, hEq, h⟩)
  push Not at hnot'
  obtain ⟨k, hki, hkj, hk⟩ := hnot'
  have hkEq := le_antisymm hk (hqi k)
  exact mem_voronoiVertices_iff.mpr ⟨i, j, k, hi, hj,
    mem_voronoiDiagram_iff.mpr (fun l => hkEq ▸ hqi l), hij, hki.symm, hkj.symm⟩

end Cslib.Algorithms.Lean.Geometry
