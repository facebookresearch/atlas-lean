/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Abel

/-!
# Reducing weighted edge cover to weighted matching on the same graph

Paying separately for a cheapest edge at every vertex gives a baseline. A matching
can replace two endpoint payments with one edge payment. Maximize the resulting
savings over *all* matchings, not merely perfect or maximum-cardinality matchings.
-/

@[expose] public section

namespace SimpleGraph.WeightedEdgeCover

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {W : Type*} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

/-- **Edge cover of a finite simple graph.** Each vertex must belong to at least one
chosen edge. Edges are unordered and costed once, even if chosen by both endpoints.

Source: Bandyapadhyay, Maheshwari and Smid, [§1, p. 1](https://arxiv.org/pdf/2109.07524v1#page=1),
for the weighted edge-cover objective in the bipartite case. -/
def Covers (C : Finset G.edgeSet) : Prop := ∀ v : V, ∃ e ∈ C, v ∈ e.val

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- **Feasibility of edge cover.** The finite graph admits a cover exactly when
no vertex is isolated. For the empty vertex type this condition holds vacuously.

Source: Bandyapadhyay et al., [§1, p. 1](https://arxiv.org/pdf/2109.07524v1#page=1), for the
coverage requirement. The boundary case is included here. -/
theorem exists_cover_iff [Finite V] : (∃ C, Covers G C) ↔ ∀ v, ∃ u, G.Adj v u := by
  classical
  let := Fintype.ofFinite V
  constructor
  · rintro ⟨C,h⟩ v; obtain ⟨e,he,hv⟩ := h v
    exact ⟨Sym2.Mem.other hv,by apply (G.mem_edgeSet).mp; rw [Sym2.other_spec hv]; exact e.2⟩
  · intro h; refine ⟨univ,fun v => ?_⟩
    obtain ⟨u,hu⟩ := h v; exact ⟨⟨s(v, u),hu⟩,mem_univ _,Sym2.mem_mk_left ..⟩

private abbrev incident (v : V) : Finset G.edgeSet := univ.filter fun e => v ∈ e.val
private lemma mem_incident {v : V} {e : G.edgeSet} : e ∈ incident G v ↔ v ∈ e.val := by
  simp [incident]

/-- **Cheapest incident price.** At a nonisolated vertex this is the minimum over
its incident edges. The fallback zero only makes the definition total: an isolated
vertex does not thereby become coverable.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for edge-cover
costs. The per-vertex baseline in this reduction is defined here. -/
def price (w : G.edgeSet → W) (v : V) : W :=
  let I := (univ : Finset G.edgeSet).filter fun e => v ∈ e.val
  if h : I.Nonempty then I.inf' h w else 0

omit [IsOrderedAddMonoid W] in
private lemma price_le (w : G.edgeSet → W) {v : V} {e : G.edgeSet} (inc : v ∈ e.val) :
    price G w v ≤ w e := by
  have mem := (mem_incident G).mpr inc
  have non : (incident G v).Nonempty := ⟨e,mem⟩
  simpa only [price,dite_eq_left non] using inf'_le w mem

/-- **Saving from using a matching edge.** Subtract its actual cost from the sum of
the separate cheapest prices of its two distinct endpoints. A saving can be negative
even when all edge costs are nonnegative.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for matching
reductions of weighted edge cover. This same-graph saving and its exactness are proved here. -/
def saving (w : G.edgeSet → W) (e : G.edgeSet) : W := (∑ v ∈ e.val.toFinset, price G w v) - w e

/-- **Unmatched vertices.** These vertices do not belong to any edge in the selected
family. If that family is a matching, exactly these vertices require an extra choice
of incident cover edge.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for the
edge-cover problem. The same-graph completion is proved here. -/
def exposed (M : Finset G.edgeSet) : Finset V := (M.biUnion fun e => e.val.toFinset)ᶜ

omit [DecidableRel G.Adj] in
private lemma mem_exposed {v : V} {M : Finset G.edgeSet} :
    v ∈ exposed G M ↔ ∀ e ∈ M, v ∉ e.val := by
  simp [exposed,Sym2.mem_toFinset]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma no_shared {M : Finset G.edgeSet} (h : G.lineGraph.IsIndepSet M)
    {e f : G.edgeSet} (he : e ∈ M) (hf : f ∈ M) (ne : e ≠ f) :
    Disjoint e.val.toFinset f.val.toFinset := by
  refine Finset.disjoint_left.mpr fun v hv hv' => h he hf ne (lineGraph_adj_iff_exists.mpr
    ⟨ne,v,Sym2.mem_toFinset.mp hv,Sym2.mem_toFinset.mp hv'⟩)

omit [IsOrderedAddMonoid W] in
private lemma account (w : G.edgeSet → W) {M : Finset G.edgeSet}
    (matchM : G.lineGraph.IsIndepSet M) :
    (∑ e ∈ M, w e) + (∑ v ∈ exposed G M, price G w v) =
      (∑ v, price G w v) - ∑ e ∈ M, saving G w e := by
  have sums := sum_biUnion (s := M) (t := fun e : G.edgeSet => e.val.toFinset)
    (f := price G w) (fun _ he _ hf ne => no_shared G matchM he hf ne)
  have all := sum_add_sum_compl (M.biUnion fun e => e.val.toFinset) (price G w)
  unfold exposed saving; rw [sum_sub_distrib,← sums,← all]; abel

/-- **Extend a matching by incident choices.** Keep its edges and add the chosen edge
at every still-uncovered vertex. A set union prevents double billing. The construction
also covers when choices are not cheapest, provided every choice is incident.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for the cover
objective. This explicit completion on the original graph is supplied here. -/
def extend (pick : V → G.edgeSet) (M : Finset G.edgeSet) : Finset G.edgeSet :=
  M ∪ (exposed G M).image pick

omit [DecidableRel G.Adj] in
private lemma covers_extend (pick : V → G.edgeSet) (inc : ∀ v, v ∈ (pick v).val)
    (M : Finset G.edgeSet) :
    Covers G (extend G pick M) := by
  intro v; by_cases hv : v ∈ exposed G M
  · exact ⟨pick v,mem_union_right _ (mem_image_of_mem _ hv),inc v⟩
  · rw [mem_exposed] at hv; push Not at hv
    obtain ⟨e,he,hve⟩ := hv; exact ⟨e,mem_union_left _ he,hve⟩

private lemma extend_cost (w : G.edgeSet → W) (nonneg : ∀ e, 0 ≤ w e)
    (pick : V → G.edgeSet) (cheap : ∀ v, w (pick v) = price G w v)
    {M : Finset G.edgeSet} (hM : G.lineGraph.IsIndepSet M) :
    ∑ e ∈ extend G pick M, w e ≤ (∑ v, price G w v) - ∑ e ∈ M, saving G w e := by
  rw [← account G w hM]
  have un : ∑ e ∈ extend G pick M, w e ≤
      (∑ e ∈ M, w e) + ∑ e ∈ (exposed G M).image pick, w e := by
    unfold extend; rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun e _ => nonneg e)
  apply un.trans
  have im := sum_image_le_of_nonneg (s := exposed G M) (g := pick) (f := w) (fun e _ => nonneg e)
  exact add_le_add_right (im.trans_eq (sum_congr rfl fun v _ => cheap v)) _

-- Each vertex selects an edge from a competitor. Edges selected by both their ends
-- form a matching. Each unmatched vertex then has its own distinct witness edge.
private def doubles (C : Finset G.edgeSet) (pick : V → G.edgeSet) : Finset G.edgeSet :=
  C.filter fun e => ∀ x ∈ e.val.toFinset, pick x = e

omit [DecidableRel G.Adj] in
private lemma double_owns {C : Finset G.edgeSet} {pick : V → G.edgeSet} {e : G.edgeSet}
    (he : e ∈ doubles G C pick) {x : V} (hx : x ∈ e.val) : pick x = e :=
  (mem_filter.mp he).2 _ (Sym2.mem_toFinset.mpr hx)

omit [DecidableRel G.Adj] in
private lemma double_matching (C : Finset G.edgeSet) (pick : V → G.edgeSet) :
    G.lineGraph.IsIndepSet (doubles G C pick) := by
  intro e he f hf ne adj
  obtain ⟨_,v,ev,fv⟩ := lineGraph_adj_iff_exists.mp adj
  exact ne ((double_owns G he ev).symm.trans (double_owns G hf fv))

omit [Fintype V] [DecidableEq V] in
private lemma two_ends {e : Sym2 V} {u v : V} (ne : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) :
    e = s(u, v) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | contradiction | rfl | exact Sym2.eq_swap

private lemma matching_from_cover (w : G.edgeSet → W) (nonneg : ∀ e, 0 ≤ w e)
    {C : Finset G.edgeSet} (cover : Covers G C) :
    ∃ M : Finset G.edgeSet, G.lineGraph.IsIndepSet M ∧ M ⊆ C ∧
      (∑ v, price G w v) - ∑ e ∈ M, saving G w e ≤ ∑ e ∈ C, w e := by
  choose pick inp inc using cover
  let M := doubles G C pick
  let U := exposed G M
  have hm := double_matching G C pick
  have within : M ⊆ C := filter_subset ..
  have unique : Set.InjOn pick (U : Set V) := by
    intro x hx y hy eq; by_contra ne
    have both := two_ends ne (inc x) (show y ∈ (pick x).val from eq ▸ inc y)
    have double : pick x ∈ M := by
      apply mem_filter.mpr; refine ⟨inp x,fun z hz => ?_⟩
      have mem := Sym2.mem_toFinset.mp hz; rw [both,Sym2.mem_iff] at mem
      rcases mem with rfl | rfl
      · rfl
      · exact eq.symm
    exact ((mem_exposed G).mp hx _ double) (inc x)
  have disj : Disjoint M (U.image pick) := by
    apply Finset.disjoint_left.mpr; intro e he hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hit; exact ((mem_exposed G).mp hx _ he) (inc x)
  have subset : M ∪ U.image pick ⊆ C := union_subset within (image_subset_iff.mpr fun x _ => inp x)
  refine ⟨M,hm,within,?_⟩
  rw [← account G w hm]
  calc (∑ e ∈ M, w e) + (∑ v ∈ U, price G w v) ≤
        (∑ e ∈ M, w e) + ∑ v ∈ U, w (pick v) :=
          add_le_add_right (sum_le_sum fun x _ => price_le G w (inc x)) _
       _ = ∑ e ∈ M ∪ U.image pick, w e := by rw [sum_union disj,sum_image unique]
       _ ≤ ∑ e ∈ C, w e := sum_le_sum_of_subset_of_nonneg subset (fun e _ _ => nonneg e)

/-- **All graph matchings as finite edge families.** A family of actual edges is a
matching exactly when it is independent in Mathlib's line graph: no two chosen edges
share a vertex. The empty matching is included, even when there are negative savings.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for the graph
matching context. Here the maximization uses the original graph rather than an auxiliary graph. -/
def matchings : Finset (Finset G.edgeSet) :=
  letI : DecidableRel G.lineGraph.Adj := fun _ _ => decidable_of_iff' _ lineGraph_adj_iff_exists
  (univ : Finset G.edgeSet).powerset.filter fun M => G.lineGraph.IsIndepSet M

private lemma mem_matchings {M : Finset G.edgeSet} :
    M ∈ matchings G ↔ G.lineGraph.IsIndepSet M := by
  simp [matchings]

private lemma empty_matching : (∅ : Finset G.edgeSet) ∈ matchings G := by
  rw [mem_matchings]; simp [SimpleGraph.isIndepSet_iff]

/-- **Maximum matching saving.** Sum the edge savings over vertex-disjoint edges and
take the greatest such sum. This is an unconstrained weighted matching problem, not
a perfect matching problem and not a request for as many edges as possible.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for the
edge-cover objective and its relation to matching. This savings formulation is proved here. -/
def maxSaving (w : G.edgeSet → W) : W :=
  (matchings G).sup' ⟨∅,by simp [matchings, SimpleGraph.isIndepSet_iff]⟩
    fun M => ∑ e ∈ M, saving G w e

omit [IsOrderedAddMonoid W] in
private lemma attained (w : G.edgeSet → W) : ∃ M : Finset G.edgeSet,
    G.lineGraph.IsIndepSet M ∧ maxSaving G w = ∑ e ∈ M, saving G w e := by
  obtain ⟨M,hm,eq⟩ := exists_mem_eq_sup' (show (matchings G).Nonempty from ⟨_,empty_matching G⟩)
    (fun M => ∑ e ∈ M, saving G w e)
  exact ⟨M,(mem_matchings G).mp hm,eq⟩

omit [IsOrderedAddMonoid W] in
private lemma saving_le (w : G.edgeSet → W) {M : Finset G.edgeSet} (h : G.lineGraph.IsIndepSet M) :
    ∑ e ∈ M, saving G w e ≤ maxSaving G w :=
  le_sup' (fun N : Finset G.edgeSet => ∑ e ∈ N, saving G w e) ((mem_matchings G).mpr h)

/-- **Every cover pays at least baseline minus maximum saving.** From any cover,
assign one incident cover edge to each vertex. Edges assigned twice form a matching;
singly assigned edges charge distinct uncovered vertices. Edges assigned zero times
may be discarded without increasing cost when all costs are nonnegative.

Source: Bandyapadhyay et al., [§1, p. 1](https://arxiv.org/pdf/2109.07524v1#page=1), for the
bipartite cover objective. The charge assignment proving this lower bound is given here. -/
theorem lower_bound (w : G.edgeSet → W) (nonneg : ∀ e, 0 ≤ w e) {C : Finset G.edgeSet}
    (ok : Covers G C) : (∑ v, price G w v) - maxSaving G w ≤ ∑ e ∈ C, w e := by
  obtain ⟨M,m,_,le⟩ := matching_from_cover G w nonneg ok
  exact (sub_le_sub_left (saving_le G w m) _).trans le

/-- **Complete a maximum-saving matching to an optimal cover for nonnegative costs.**
Suppose every vertex has a cheapest incident edge. Each unmatched vertex chooses one.
All choices among ties and all maximizing matchings work. Counting each edge once,
the set cost equals the vertex baseline less the maximum matching saving.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for minimum-weight
edge cover. This same-graph reduction and its reconstruction identity are proved here. -/
theorem extend_spec (w : G.edgeSet → W) (nonneg : ∀ e, 0 ≤ w e) (pick : V → G.edgeSet)
    (inc : ∀ v, v ∈ (pick v).val) (cheap : ∀ v, w (pick v) = price G w v)
    {M : Finset G.edgeSet} (hM : G.lineGraph.IsIndepSet M)
    (best : ∀ N : Finset G.edgeSet, G.lineGraph.IsIndepSet N →
      ∑ e ∈ N, saving G w e ≤ ∑ e ∈ M, saving G w e) :
    let C := extend G pick M
    Covers G C ∧ (∑ e ∈ C, w e) = (∑ v, price G w v) - maxSaving G w ∧
      ∀ A : Finset G.edgeSet, Covers G A → ∑ e ∈ C, w e ≤ ∑ e ∈ A, w e := by
  have ok := covers_extend G pick inc M
  obtain ⟨N,mat,eq⟩ := attained G w
  have val : (∑ e ∈ M, saving G w e) = maxSaving G w :=
    le_antisymm (saving_le G w hM) (eq.trans_le (best N mat))
  have up := extend_cost G w nonneg pick cheap hM
  rw [val] at up
  exact ⟨ok,le_antisymm up (lower_bound G w nonneg ok),
    fun A h => up.trans (lower_bound G w nonneg h)⟩

/-- **Exact minimum weighted edge-cover formula.** If no vertex is isolated, the
least cost of any edge cover is the sum of the cheapest incident costs at the vertices
minus the maximum matching saving. This theorem is for arbitrary finite simple graphs,
including nonbipartite graphs, and nonnegative (not necessarily positive) edge costs.

Source: Bandyapadhyay et al., [§1, p. 1](https://arxiv.org/pdf/2109.07524v1#page=1), for bipartite weighted
edge cover and its reduction to perfect matching on an auxiliary graph. The same-graph
maximum-savings formula is proved here. -/
theorem isLeast_coverCost (w : G.edgeSet → W) (nonneg : ∀ e, 0 ≤ w e)
    (noIso : ∀ v, ∃ u, G.Adj v u) :
    IsLeast {z : W | ∃ C : Finset G.edgeSet, Covers G C ∧ ∑ e ∈ C, w e = z}
      ((∑ v, price G w v) - maxSaving G w) := by
  have choices (v : V) : ∃ e : G.edgeSet, v ∈ e.val ∧ w e = price G w v := by
    obtain ⟨u,hu⟩ := noIso v
    have non : (incident G v).Nonempty := ⟨⟨s(v, u),hu⟩,(mem_incident G).mpr (Sym2.mem_mk_left ..)⟩
    obtain ⟨e,he,eq⟩ := exists_mem_eq_inf' non w
    exact ⟨e,(mem_incident G).mp he,by simpa only [price,dite_eq_left non] using eq.symm⟩
  choose pick inc cheap using choices
  obtain ⟨M,hM,val⟩ := attained G w
  obtain ⟨ok,cost,_⟩ := extend_spec G w nonneg pick inc cheap hM
    (fun N h => (saving_le G w h).trans_eq val)
  exact ⟨⟨_,ok,cost⟩,fun _ ⟨_,h,eq⟩ => eq ▸ lower_bound G w nonneg h⟩

/-- **Every minimum-cost cover for nonnegative prices contains a maximum-saving matching.**
This is containment, not inclusion-minimality: an optimal cover can retain redundant
zero-cost edges. Assign each vertex an incident cover edge and retain the edges assigned
by both endpoints to obtain the matching.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for weighted edge
cover. The extraction certificate for the original graph is proved here. -/
theorem optimal_contains_matching (w : G.edgeSet → W) (nonneg : ∀ e, 0 ≤ w e)
    {C : Finset G.edgeSet} (cover : Covers G C)
    (minimum : ∀ A : Finset G.edgeSet, Covers G A → ∑ e ∈ C, w e ≤ ∑ e ∈ A, w e) :
    ∃ M ⊆ C, G.lineGraph.IsIndepSet M ∧ (∑ e ∈ M, saving G w e) = maxSaving G w := by
  obtain ⟨M,hm,sub,le⟩ := matching_from_cover G w nonneg cover
  have noIso := (exists_cover_iff G).mp ⟨C,cover⟩
  obtain ⟨A,hA,val⟩ := (isLeast_coverCost G w nonneg noIso).1
  have cmp := le.trans ((minimum A hA).trans_eq val)
  exact ⟨M,sub,hm,le_antisymm (saving_le G w hm) ((sub_le_sub_iff_left _).mp cmp)⟩

/-- **Canonical cheapest incident choice from an edge ordering.** For a supplied
complete edge list and a graph with no isolated vertices, pick a least-price incident
edge at each vertex. The first minimizing edge in the list breaks ties; repeated list
entries do not change optimality. The order is not used to define the value formula.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for the weighted
cover problem. This deterministic tie rule is supplied here. -/
def cheapest (w : G.edgeSet → W) (edges : List G.edgeSet) (all : ∀ e, e ∈ edges)
    (noIso : ∀ v, ∃ u, G.Adj v u) (v : V) : G.edgeSet :=
  (edges.filter (fun e => decide (v ∈ e.val))).minOn w (by
    obtain ⟨u,hu⟩ := noIso v
    let e : G.edgeSet := ⟨s(v, u),hu⟩
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨all e,decide_eq_true (Sym2.mem_mk_left ..)⟩))

omit [IsOrderedAddMonoid W] in
private lemma cheapest_spec (w : G.edgeSet → W) (edges : List G.edgeSet) (all : ∀ e, e ∈ edges)
    (noIso : ∀ v, ∃ u, G.Adj v u) (v : V) :
    v ∈ (cheapest G w edges all noIso v).val ∧
      w (cheapest G w edges all noIso v) = price G w v := by
  let localEdges := edges.filter (fun e => decide (v ∈ e.val))
  let p := cheapest G w edges all noIso v
  have mem : p ∈ localEdges := List.minOn_mem
  have inc := of_decide_eq_true (List.mem_filter.mp mem).2
  refine ⟨inc,le_antisymm ?_ (price_le G w inc)⟩
  have non : (incident G v).Nonempty := ⟨p,(mem_incident G).mpr inc⟩
  obtain ⟨e,he,eq⟩ := exists_mem_eq_inf' non w
  simp only [price,dite_eq_left non,eq]
  apply List.apply_minOn_le_of_mem
  exact List.mem_filter.mpr ⟨all e,decide_eq_true ((mem_incident G).mp he)⟩

/-- **Find a maximum-saving matching among the listed edges.** Enumerate sublists,
convert each to a set, keep the matchings and maximize total saving. This is a maximum
on the whole graph when the list contains every edge; repeats are allowed. The search
is exhaustive, with no polynomial running-time claim.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for reduction
of weighted edge cover to matching; this reference enumeration is supplied here. -/
def bestMatching (w : G.edgeSet → W) (edges : List G.edgeSet) : Finset G.edgeSet :=
  letI : DecidableRel G.lineGraph.Adj := fun _ _ => decidable_of_iff' _ lineGraph_adj_iff_exists
  let candidates := (edges.sublists.map List.toFinset).filter
    (fun M : Finset G.edgeSet => decide (G.lineGraph.IsIndepSet M))
  (candidates.maxOn? (fun M => ∑ e ∈ M, saving G w e)).getD ∅

omit [IsOrderedAddMonoid W] in
private lemma bestMatching_spec (w : G.edgeSet → W) (edges : List G.edgeSet)
    (all : ∀ e, e ∈ edges) :
    let M := bestMatching G w edges
    G.lineGraph.IsIndepSet M ∧ ∀ N : Finset G.edgeSet, G.lineGraph.IsIndepSet N →
      ∑ e ∈ N, saving G w e ≤ ∑ e ∈ M, saving G w e := by
  let : DecidableRel G.lineGraph.Adj := fun _ _ => decidable_of_iff' _ lineGraph_adj_iff_exists
  let cs := (edges.sublists.map List.toFinset).filter
    fun M : Finset G.edgeSet => decide (G.lineGraph.IsIndepSet M)
  have iff (M : Finset G.edgeSet) : M ∈ cs ↔ G.lineGraph.IsIndepSet M := by
    constructor
    · intro h; exact of_decide_eq_true (List.mem_filter.mp h).2
    · intro h; refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
      let l := edges.filter (fun e => decide (e ∈ M))
      refine List.mem_map.mpr ⟨l,List.mem_sublists.mpr (List.filter_sublist ..),?_⟩
      ext e; simp [l,all]
  have non : cs ≠ [] := List.ne_nil_of_mem ((iff ∅).mpr ((mem_matchings G).mp (empty_matching G)))
  let f (M : Finset G.edgeSet) := ∑ e ∈ M, saving G w e
  have val : bestMatching G w edges = cs.maxOn f non := by
    unfold bestMatching; change (cs.maxOn? f).getD ∅ = _
    rw [List.maxOn?_eq_some_maxOn non]; rfl
  dsimp only; rw [val]
  exact ⟨(iff _).mp List.maxOn_mem,fun N h => List.le_apply_maxOn_of_mem (f := f) ((iff _).mpr h)⟩

/-- **Solve weighted edge cover or report an isolated vertex obstruction.** On a
complete input edge list, return `none` precisely for an infeasible instance. Otherwise
the finite reference matching search and cheapest-edge completion return an actual
set of edges of the original graph. The empty graph returns the empty cover.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for minimum-weight
edge cover. This original-graph reference solver and its exactness are proved here. -/
def solve (w : G.edgeSet → W) (edges : List G.edgeSet) (all : ∀ e, e ∈ edges) :
    Option (Finset G.edgeSet) :=
  if h : ∀ v, ∃ u, G.Adj v u then
    some (extend G (cheapest G w edges all h) (bestMatching G w edges))
  else none

/-- **Optimality of the edge-cover solver for nonnegative costs.** Supply a list
containing every edge. Failure means that a vertex is isolated and no cover exists.
On success the returned set covers every vertex, has cost equal to the vertex baseline
minus the maximum matching saving, and costs no more than any other cover.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for the cover
objective. Correctness of this matching reduction is proved here. -/
theorem solve_spec (w : G.edgeSet → W) (nonneg : ∀ e, 0 ≤ w e) (edges : List G.edgeSet)
    (all : ∀ e, e ∈ edges) :
    match solve G w edges all with
    | none => ¬ ∃ C, Covers G C
    | some C => Covers G C ∧ (∑ e ∈ C, w e) = (∑ v, price G w v) - maxSaving G w ∧
        ∀ A : Finset G.edgeSet, Covers G A → ∑ e ∈ C, w e ≤ ∑ e ∈ A, w e := by
  by_cases feas : ∀ v, ∃ u, G.Adj v u
  · simp only [solve,dite_eq_left feas]
    obtain ⟨m,best⟩ := bestMatching_spec G w edges all
    exact extend_spec G w nonneg _ (fun v => (cheapest_spec G w edges all feas v).1)
      (fun v => (cheapest_spec G w edges all feas v).2) m best
  · simp only [solve,dite_eq_right feas]; exact fun hc => feas ((exists_cover_iff G).mp hc)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- **Unit prices recover the cardinality identity on graphs without isolated vertices.**
On a finite simple graph with no isolated vertex the saving is one per matching edge.
The least cover cardinality is therefore the number of vertices minus the maximum
matching size, expressed here as the independence number of the line graph.

Source: Bandyapadhyay et al., [§1](https://arxiv.org/pdf/2109.07524v1#page=1), for the edge-cover
objective; this is the unit specialization of the weighted reduction proved here. -/
theorem unit_coverCard (noIso : ∀ v, ∃ u, G.Adj v u) :
    IsLeast {n : ℕ | ∃ C : Finset G.edgeSet, Covers G C ∧ C.card = n}
      (Fintype.card V - G.lineGraph.indepNum) := by
  classical
  let w := fun _ : G.edgeSet => (1 : ℤ)
  have prices (v : V) : price G w v = 1 := by
    obtain ⟨u,hu⟩ := noIso v
    have non : (incident G v).Nonempty := ⟨⟨s(v, u),hu⟩,(mem_incident G).mpr (Sym2.mem_mk_left ..)⟩
    simp [price,w,non]
  have gains (e : G.edgeSet) : saving G w e = 1 := by
    simp [saving,prices,Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.2),w]
  have sumGain (M : Finset G.edgeSet) : (∑ e ∈ M, saving G w e) = (M.card : ℤ) := by simp [gains]
  have opt : maxSaving G w = (G.lineGraph.indepNum : ℤ) := by
    obtain ⟨M,hm,eq⟩ := attained G w
    obtain ⟨N,hn⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G.lineGraph)
    apply le_antisymm
    · rw [eq,sumGain]; exact_mod_cast hm.card_le_indepNum
    · have le := saving_le G w hn.isIndepSet; rwa [sumGain,hn.card_eq] at le
  obtain ⟨⟨C,ok,eq⟩,least⟩ := isLeast_coverCost G w (by simp [w]) noIso
  simp only [opt,prices] at eq least
  simp [w] at eq
  refine ⟨⟨C,ok,by omega⟩,?_⟩
  rintro n ⟨S,hs,rfl⟩
  have le := least (show (∑ e ∈ S, w e) ∈ {z : ℤ | ∃ t, Covers G t ∧ ∑ e ∈ t, w e = z} from
    ⟨S,hs,rfl⟩)
  simp [w] at le; omega

end SimpleGraph.WeightedEdgeCover
