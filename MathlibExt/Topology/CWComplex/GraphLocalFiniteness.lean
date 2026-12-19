/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Graph
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Local compactness of CW graphs

The criterion counts distinct incident edges, not distinct neighbors. It allows loops,
parallel edges, isolated vertices, and arbitrary sets of vertices and edges.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, author's revised online edition
  (https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 4, §1, p. 35.
-/

public noncomputable section
open Set Topology Filter Metric

universe u
namespace Topology.CWComplex.OneSkeletonGraph
variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
local notation "C₀" => (univ : Set X)
private abbrev V (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  RelCWComplex.cell (univ : Set X) 0
private abbrev E (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  RelCWComplex.cell (univ : Set X) 1
private abbrev pt (v : V X) := RelCWComplex.map 0 v ![]
private abbrev edge (e : E X) := RelCWComplex.openCell 1 e
private abbrev bar (e : E X) := RelCWComplex.closedCell 1 e
private abbrev edgesAt (x : X) := {e : E X | x ∈ bar e}
private theorem frontier_vertex {e : E X} {x : X} (hx : x ∈ RelCWComplex.cellFrontier 1 e) :
    ∃ v : V X, x = pt v := by
  obtain ⟨a, b, eq⟩ := CWComplex.exists_cellFrontier_one_eq e
  rw [eq] at hx; simp only [RelCWComplex.closedCell_zero_eq_singleton] at hx
  exact hx.elim (fun h ↦ ⟨a, h⟩) (fun h ↦ ⟨b, h⟩)
private theorem vertex_out (v : V X) (e : E X) : pt v ∉ edge e := by
  have h := RelCWComplex.disjoint_openCell_of_ne (C := C₀) (i := v) (j := e) (by simp)
  apply h.notMem_of_mem_left
  rw [RelCWComplex.openCell_zero_eq_singleton]; rfl
private theorem interior_bar {e d : E X} {x : X} (hx : x ∈ edge e) (hd : x ∈ bar d) : e = d := by
  change x ∈ RelCWComplex.closedCell 1 d at hd
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hd
  rcases hd with h | h
  · obtain ⟨v, rfl⟩ := frontier_vertex h; exact (vertex_out v e hx).elim
  · exact eq_of_heq (Sigma.mk.inj (RelCWComplex.eq_of_not_disjoint_openCell
      (not_disjoint_iff.mpr ⟨x, hx, h⟩))).2
private theorem edgesAt_vertex (v : V X) :
    edgesAt (pt v) = (OneSkeletonGraph C₀).incidenceSet v := by
  ext e; change pt v ∈ RelCWComplex.closedCell 1 e ↔ ∃ w, (OneSkeletonGraph C₀).IsLink e v w
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell, mem_union,
    or_iff_left (vertex_out v e)]
  constructor
  · intro h; obtain ⟨a, b, eq⟩ := CWComplex.exists_cellFrontier_one_eq e
    simp only [RelCWComplex.closedCell_zero_eq_singleton, singleton_union] at eq
    rw [eq] at h; rcases h with h | h
    · obtain rfl : v = a := RelCWComplex.injective_map_zero C₀ h
      exact ⟨b, (OneSkeletonGraph.isLink_iff_pair _ _ _).mpr eq⟩
    · obtain rfl : v = b := RelCWComplex.injective_map_zero C₀ h
      exact ⟨a, (OneSkeletonGraph.isLink_iff_pair _ _ _).mpr (eq.trans (pair_comm ..))⟩
  · rintro ⟨w, h⟩; rw [(OneSkeletonGraph.isLink_iff_pair _ _ _).mp h]; exact mem_insert _ _

theorem vertex_mem_closedCell_iff (v : RelCWComplex.cell C₀ 0) (e : RelCWComplex.cell C₀ 1) :
    RelCWComplex.map 0 v ![] ∈ RelCWComplex.closedCell 1 e ↔ (OneSkeletonGraph C₀).Inc e v := by
  change e ∈ edgesAt (pt v) ↔ _; rw [edgesAt_vertex]; rfl

-- From here on the CW structure has no cells of dimension greater than one.
variable (dim : ∀ n, IsEmpty (RelCWComplex.cell (univ : Set X) (n + 2)))
include dim
private theorem point_cases (x : X) : (∃ v : V X, x = pt v) ∨ ∃ e : E X, x ∈ edge e := by
  have hx : x ∈ ⋃ n, ⋃ j, RelCWComplex.openCell (C := C₀) n j :=
    (CWComplex.iUnion_openCell_eq_complex (C := C₀)).symm ▸ mem_univ x
  obtain ⟨(_ | (_ | n)), j, h⟩ := mem_iUnion₂.mp hx
  · rw [RelCWComplex.openCell_zero_eq_singleton] at h; exact Or.inl ⟨j, h⟩
  · exact Or.inr ⟨j, h⟩
  · exact (dim n).false j |>.elim

variable [T2Space X]

private theorem weak_closed {S : Set X} (h : ∀ e : E X, (S ∩ edge e).Finite ∨ bar e ⊆ S) :
    IsClosed S := by
  apply CWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell (subset_univ _)
  rintro (_ | (_ | n)) hn j
  · omega
  · exact (h j).imp (fun hf ↦ hf.isClosed)
      (fun hs ↦ inter_eq_right.mpr hs ▸ RelCWComplex.isClosed_closedCell)
  · exact (dim n).false j |>.elim

-- The star consists of x and the open edges whose closures contain x. It need not
-- include the other endpoints of those edges. Loops cause no special case here.
private def star (x : X) := {x} ∪ ⋃ e ∈ edgesAt x, edge e

private theorem star_nhds (x : X) : star x ∈ 𝓝 x := by
  suffices h : IsClosed (star x)ᶜ from (isClosed_compl_iff.mp h).mem_nhds (Or.inl rfl)
  apply weak_closed dim; intro e
  by_cases he : e ∈ edgesAt x
  · left; apply (finite_empty.subset ?_); rintro y ⟨hs, hy⟩
    exact hs (Or.inr (mem_iUnion₂.mpr ⟨e, he, hy⟩))
  · right; intro y hy; rintro (rfl | h)
    · exact he hy
    · obtain ⟨d, hd, hy'⟩ := mem_iUnion₂.mp h
      exact he ((interior_bar hy' hy) ▸ hd)
omit dim [T2Space X] in
private theorem star_subset (x : X) : star x ⊆ insert x (⋃ e ∈ edgesAt x, bar e) := by
  rintro y (rfl | hm); exacts [mem_insert _ _, Or.inr (by
    obtain ⟨e, he, hy⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion₂.mpr ⟨e, he, RelCWComplex.openCell_subset_closedCell _ _ hy⟩)]
private theorem compact_nhds_of_finite (x : X) (h : (edgesAt x).Finite) :
    ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x := by
  exact ⟨insert x (⋃ e ∈ edgesAt x, bar e), (h.isCompact_biUnion fun _ _ ↦
    RelCWComplex.isCompact_closedCell).insert _, mem_of_superset (star_nhds dim x) (star_subset x)⟩

-- One chosen interior point per distinct edge gives a closed discrete set, even if all
-- those edges meet the same vertex. Every subset has the same closed-trace property.
private theorem sparse_closed {J : Type*} {i : J → E X} (hi : Function.Injective i) {p : J → X}
    (hp : ∀ j, p j ∈ edge (i j)) {S : Set X} (hs : S ⊆ range p) : IsClosed S := by
  apply weak_closed dim; intro e; left; apply Set.Subsingleton.finite
  rintro x ⟨hx, hxe⟩ y ⟨hy, hye⟩; obtain ⟨a, rfl⟩ := hs hx; obtain ⟨b, rfl⟩ := hs hy
  have ea := interior_bar (hp a) (RelCWComplex.openCell_subset_closedCell _ _ hxe)
  have eb := interior_bar (hp b) (RelCWComplex.openCell_subset_closedCell _ _ hye)
  exact congrArg p (hi (ea.trans eb.symm))
private theorem finite_of_compact_nhds (x : X) {K : Set X} (hc : IsCompact K) (hK : K ∈ 𝓝 x) :
    (edgesAt x).Finite := by
  classical
  have choosePt (e : edgesAt x) : ∃ p ∈ K, p ∈ edge e.val :=
    mem_closure_iff_nhds.mp
      ((RelCWComplex.closure_openCell_eq_closedCell (C := C₀) (j := e.val)).symm ▸ e.2) _ hK
  choose p hk hp using choosePt
  have hcl := sparse_closed dim Subtype.val_injective hp (S := range p) Subset.rfl
  have co := hc.of_isClosed_subset hcl (range_subset_iff.mpr hk)
  have disc : IsDiscrete (range p) := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun t ht ↦ ⟨t, sparse_closed dim Subtype.val_injective hp ht, inter_eq_left.mpr ht⟩
  have : _root_.Finite (range p) := (co.finite disc).to_subtype
  apply finite_coe_iff.mp; apply Finite.of_injective (rangeFactorization p)
  intro a b e; apply Subtype.ext
  exact interior_bar (hp a) (RelCWComplex.openCell_subset_closedCell _ _
    ((show p a = p b from congrArg Subtype.val e).symm ▸ hp b))

/-- **A CW graph is locally compact exactly when its vertices have finite incidence.**
For a Hausdorff CW space with no cells above dimension one, local compactness is equivalent
to each vertex being incident to only finitely many edges. Distinct parallel edges count
separately. A loop belongs to the incidence set of its vertex, and isolated vertices are
allowed. There is no countability or connectedness assumption on the graph.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 4, §1, p. 35, in the definition of local finiteness for graphs. -/
theorem locallyCompactSpace_iff : LocallyCompactSpace X ↔
    ∀ v, ((OneSkeletonGraph C₀).incidenceSet v).Finite := by
  constructor
  · intro _ v; obtain ⟨K, hc, hK⟩ := exists_compact_mem_nhds (pt v)
    exact edgesAt_vertex v ▸ finite_of_compact_nhds dim (pt v) hc hK
  · intro h
    have : WeaklyLocallyCompactSpace X := ⟨fun x ↦ compact_nhds_of_finite dim x (by
      rcases point_cases dim x with ⟨v, rfl⟩ | ⟨e, he⟩
      · exact edgesAt_vertex v ▸ h v
      · exact (finite_singleton e).subset fun j hj ↦ (interior_bar he hj).symm)⟩
    infer_instance

/-- **A compact neighborhood at a point of a CW graph.** In a Hausdorff CW graph, a point
has a compact neighborhood if and only if it belongs to finitely many closed edges. A point
in an open edge belongs to just that closed edge; at a vertex the count is of incident edges.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 4, §1, p. 35, for the whole-graph local compactness criterion. The
pointwise version is derived here. -/
theorem exists_compact_nhds_iff (x : X) : (∃ K ∈ 𝓝 x, IsCompact K) ↔
    {e : RelCWComplex.cell C₀ 1 | x ∈ RelCWComplex.closedCell 1 e}.Finite := by
  constructor
  · rintro ⟨K, hK, hc⟩; exact finite_of_compact_nhds dim x hc hK
  · intro h; obtain ⟨K, hc, hK⟩ := compact_nhds_of_finite dim x h; exact ⟨K, hK, hc⟩

-- On a single closed edge, take metric thickenings of the whole compact preimage of x.
-- This also works when both ends of the characteristic interval map to x.
private theorem countable_of_finite (x : X) (hf : (edgesAt x).Finite) :
    (𝓝 x).IsCountablyGenerated := by
  classical
  let T := closedBall (0 : Fin 1 → ℝ) 1
  have hc (e : E X) : (𝓝[bar e] x).IsCountablyGenerated := by
    let q : C(T, X) := ⟨fun t ↦ RelCWComplex.map 1 e t.val,
      continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn 1 e)⟩
    have rangeq : range q = bar e := by
      ext a; constructor
      · rintro ⟨z, rfl⟩; exact ⟨z.val, z.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
    let K := q ⁻¹' {x}
    have hK : IsCompact K := (isClosed_singleton.preimage q.continuous).isCompact
    have basis : (𝓝ˢ K).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ thickening (1 / (n + 1 : ℝ)) K) :=
      (hasBasis_nhdsSet_thickening hK).to_hasBasis' (by
        intro r hr; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
        exact ⟨n, trivial, thickening_mono hn.le K⟩)
        (fun n _ ↦ thickening_mem_nhdsSet K (by positivity))
    have : (𝓝ˢ K).IsCountablyGenerated := basis.isCountablyGenerated
    have eq : (𝓝ˢ K).map q = 𝓝[bar e] x := by
      rw [← q.continuous.isClosedMap.comap_nhds_eq q.continuous, map_comap, rangeq]; rfl
    rw [← eq]; infer_instance
  have all (s : Finset (E X)) : (𝓝[⋃ e ∈ s, bar e] x).IsCountablyGenerated := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, nhdsWithin_empty]
      infer_instance
    | insert i s _ ih => rw [Finset.set_biUnion_insert, nhdsWithin_union]; infer_instance
  let K := insert x (⋃ e ∈ hf.toFinset, bar e)
  have mem : K ∈ 𝓝 x := by
    simpa only [K, Finite.mem_toFinset] using mem_of_superset (star_nhds dim x) (star_subset x)
  rw [← nhdsWithin_eq_nhds.mpr mem, nhdsWithin_insert]; infer_instance

-- Defeat a proposed countable basis by excluding one point chosen from each basis
-- neighborhood on a fresh incident edge. The excluded set is closed and avoids the vertex.
private theorem finite_of_countable (x : X) [h : (𝓝 x).IsCountablyGenerated] :
    (edgesAt x).Finite := by
  classical
  rcases point_cases dim x with ⟨v, rfl⟩ | ⟨e, he⟩
  · by_contra inf
    let i := Set.Infinite.natEmbedding (edgesAt (pt v)) inf
    obtain ⟨B, hB⟩ := (𝓝 (pt v)).exists_antitone_basis
    have meet (n : ℕ) : ∃ p ∈ B n, p ∈ edge (i n).val := mem_closure_iff_nhds.mp
      ((RelCWComplex.closure_openCell_eq_closedCell (j := (i n).val)).symm ▸ (i n).2) _ (hB.mem n)
    choose p hm he using meet
    have closed := sparse_closed dim (Subtype.val_injective.comp i.injective) he
      (S := range p) Subset.rfl
    have out : pt v ∉ range p := by rintro ⟨n, eq⟩; exact vertex_out v _ (eq ▸ he n)
    obtain ⟨n, hn⟩ := hB.mem_iff.mp (closed.isOpen_compl.mem_nhds out)
    exact hn (hm n) (mem_range_self n)
  · exact (finite_singleton e).subset fun j hj ↦ (interior_bar he hj).symm

/-- **A point of a CW graph has a countable neighborhood basis exactly at finite incidence.**
A point of a Hausdorff CW graph has a countable neighborhood basis if and only if it belongs
to finitely many closed edges. In particular, countably infinitely many edges incident to a
single vertex already prevent a countable neighborhood basis there.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 4, §1, p. 35, for local compactness and finite incidence in a graph.
The pointwise countable-basis criterion is derived here. -/
theorem isCountablyGenerated_nhds_iff (x : X) : (𝓝 x).IsCountablyGenerated ↔
    {e : RelCWComplex.cell C₀ 1 | x ∈ RelCWComplex.closedCell 1 e}.Finite :=
  ⟨fun _ ↦ finite_of_countable dim x, countable_of_finite dim x⟩

/-- **First countability and local compactness coincide for CW graphs.** A Hausdorff CW
graph is first countable if and only if it is locally compact. This is a local condition;
neither statement places a bound on the total number of components.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 4, §1, p. 35, for local compactness and finite incidence in a graph.
The equivalence with first countability is derived here. -/
theorem firstCountableTopology_iff : FirstCountableTopology X ↔ LocallyCompactSpace X := by
  constructor
  · intro _; apply (locallyCompactSpace_iff dim).mpr; intro v
    exact edgesAt_vertex v ▸ finite_of_countable dim (pt v)
  · intro _; constructor; intro x; apply countable_of_finite dim x
    obtain ⟨K, hc, hK⟩ := exists_compact_mem_nhds x; exact finite_of_compact_nhds dim x hc hK

/-- **Local finiteness of the closed edge family.** The family of closed edges in a
Hausdorff CW graph is locally finite if and only if the graph is locally compact. Here
local finiteness means that every point has a neighborhood meeting only finitely many
closed edges, not just that the point lies in finitely many edges.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 4, §1, p. 35, for local compactness and finite incidence at every
vertex. The characterization by local finiteness of the indexed closed edges is derived here. -/
theorem locallyFinite_closedCell_iff : LocallyFinite (RelCWComplex.closedCell (C := C₀) 1) ↔
    LocallyCompactSpace X := by
  refine ⟨fun h ↦ (locallyCompactSpace_iff dim).mpr fun v ↦ ?_, fun h x ↦ ?_⟩
  · exact edgesAt_vertex v ▸ h.point_finite (pt v)
  · obtain ⟨K, hc, hK⟩ := exists_compact_mem_nhds x
    refine ⟨star x, star_nhds dim x, (finite_of_compact_nhds dim x hc hK).subset ?_⟩
    rintro e ⟨y, hy, (rfl | hys)⟩
    · exact hy
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hys
      exact (interior_bar hyj hy) ▸ hj

end Topology.CWComplex.OneSkeletonGraph
