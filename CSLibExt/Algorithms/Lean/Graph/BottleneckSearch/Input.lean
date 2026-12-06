/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BottleneckSearch
public import Mathlib.Order.Sym2

/-!
# Numbered edge lists for bottleneck paths

A supplied list of the edges of a simple graph on `Fin n` is an executable input to the
bottleneck search. Each edge is oriented from its smaller to its larger endpoint. Edge
keys may come from a computable linear order with a monotone map to the real weights.

Enumerating the edge set gives a canonical, noncomputable input with one occurrence per
edge and the real weight as its key. For other finite vertex types the search can instead
use a numbering of the vertices, with correctness transported along the graph isomorphism.
-/

public section

namespace Cslib.Algorithms.Lean.BottleneckSearch

open Cslib.Algorithms.Lean.MinimumSpanningTree

private theorem mk_inf_sup {n : Nat} (z : Sym2 (Fin n)) : s(z.inf, z.sup) = z :=
  Sym2.sortEquiv.left_inv z

/-- The smaller and the larger vertex of an unordered pair are two vertices in either order
exactly when the pair consists of those two vertices. -/
private theorem inf_sup_eq_iff {n : Nat} (z : Sym2 (Fin n)) (u v : Fin n) :
    (Fin.val z.inf = u ∧ Fin.val z.sup = v ∨
      Fin.val z.sup = u ∧ Fin.val z.inf = v) ↔ z = s(u, v) := by
  conv_rhs => rw [← mk_inf_sup z, Sym2.eq_iff]
  simp only [Fin.val_inj]
  exact or_congr_right and_comm

/-- The list entry of an edge of `G`, from its smaller to its larger vertex, with key `κ`. -/
@[expose] def edgeEntry {n : Nat} {G : SimpleGraph (Fin n)} {α : Type*} (κ : G.edgeSet → α)
    (d : G.edgeSet) : IndexedEdge α :=
  ⟨Fin.val d.val.inf, Fin.val d.val.sup, κ d⟩

/- The entry of an edge joins two vertices exactly when the edge consists of them. -/
theorem incident_edgeEntry_iff {n : Nat} {G : SimpleGraph (Fin n)} {α : Type*}
    (κ : G.edgeSet → α) (d : G.edgeSet) (u v : Fin n) :
    incident (edgeEntry κ d) u v ↔ d.val = s(u, v) :=
  inf_sup_eq_iff d.val u v

/- The entry of an edge has its smaller vertex first, and both vertices are below `n`. -/
theorem edgeEntry_lt {n : Nat} {G : SimpleGraph (Fin n)} {α : Type*}
    (κ : G.edgeSet → α) (d : G.edgeSet) :
    (edgeEntry κ d).left < (edgeEntry κ d).right ∧ (edgeEntry κ d).right < n := by
  have hadj : G.Adj (Sym2.inf d.val) (Sym2.sup d.val) := by
    rw [← SimpleGraph.mem_edgeSet, mk_inf_sup]
    exact d.2
  exact ⟨Fin.lt_def.mp (lt_of_le_of_ne (Sym2.inf_le_sup d.val) hadj.ne), (Sym2.sup d.val).isLt⟩

/- **A list of the edges of a simple graph is a faithful edge-list input.** Let `L` contain
every edge of a simple graph `G` on `Fin n`, with keys `κ`. Every entry of `L.map (edgeEntry κ)`
joins two vertices below `n`, the smaller one first. Two vertices are adjacent in `G` exactly when
they are distinct and an entry joins them, and an entry joining two vertices carries the key of
the edge between them. -/
theorem edgeEntries_spec {n : Nat} {G : SimpleGraph (Fin n)} {α : Type*}
    (κ : G.edgeSet → α) {L : List G.edgeSet} (hL : ∀ d, d ∈ L) :
    (∀ e ∈ L.map (edgeEntry κ), e.left < e.right ∧ e.right < n) ∧
      (∀ u v : Fin n, G.Adj u v ↔ u ≠ v ∧ ∃ e ∈ L.map (edgeEntry κ), incident e u v) ∧
      ∀ e ∈ L.map (edgeEntry κ), ∀ u v : Fin n, incident e u v →
        ∃ d : G.edgeSet, d.val = s(u, v) ∧ e.key = κ d := by
  refine ⟨?_, fun u v ↦ ⟨fun h ↦ ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
    exact edgeEntry_lt κ d
  · exact ⟨h.ne, edgeEntry κ ⟨s(u, v), h⟩, List.mem_map_of_mem (hL _),
      (incident_edgeEntry_iff κ _ u v).mpr rfl⟩
  · rintro ⟨-, e, he, hinc⟩
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
    rw [← SimpleGraph.mem_edgeSet, ← (incident_edgeEntry_iff κ d u v).mp hinc]
    exact d.2
  · intro e he u v hinc
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
    exact ⟨d, (incident_edgeEntry_iff κ d u v).mp hinc, rfl⟩

/- A simple graph on `Fin n` is the list graph of the entries of any list containing all its
edges. -/
theorem listGraph_edgeEntries {n : Nat} {G : SimpleGraph (Fin n)} {α : Type*}
    (κ : G.edgeSet → α) {L : List G.edgeSet} (hL : ∀ d, d ∈ L) :
    listGraph n (L.map (edgeEntry κ)) = G :=
  SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ((edgeEntries_spec κ hL).2.1 u v).symm)

/- A duplicate-free list of all the edges gives one entry per edge: as many entries as edges,
with pairwise distinct ordered ends. -/
theorem edgeEntries_length_nodup {n : Nat} {G : SimpleGraph (Fin n)} [Fintype G.edgeSet]
    {α : Type*} (κ : G.edgeSet → α) {L : List G.edgeSet} (hL : ∀ d, d ∈ L) (hnd : L.Nodup) :
    (L.map (edgeEntry κ)).length = Fintype.card G.edgeSet ∧
      ((L.map (edgeEntry κ)).map fun e ↦ (e.left, e.right)).Nodup := by
  classical
  refine ⟨?_, ?_⟩
  · rw [List.length_map, ← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    exact Finset.eq_univ_iff_forall.mpr fun d ↦ List.mem_toFinset.mpr (hL d)
  · rw [List.map_map]
    refine hnd.map fun d d' h ↦ Subtype.ext ?_
    have h1 : Sym2.inf d.val = Sym2.inf d'.val := Fin.ext (congrArg Prod.fst h)
    have h2 : Sym2.sup d.val = Sym2.sup d'.val := Fin.ext (congrArg Prod.snd h)
    rw [← mk_inf_sup d.val, ← mk_inf_sup d'.val, h1, h2]

/- **Exact weights through keys.** Suppose `L` contains every edge and `φ` sends each edge's
key to its real weight. Then every entry joining two vertices has the weight of the edge
between them as its `φ`-image, and every edge has such an entry. -/
theorem edgeEntries_weight {n : Nat} {G : SimpleGraph (Fin n)} {α : Type*}
    (κ : G.edgeSet → α) {L : List G.edgeSet} (hL : ∀ d, d ∈ L) (w : G.edgeSet → ℝ)
    {φ : α → ℝ} (hκ : ∀ d, φ (κ d) = w d) :
    (∀ e ∈ L.map (edgeEntry κ), ∀ u v : Fin n, incident e u v →
        edgeWeight w s(u, v) = φ e.key) ∧
      ∀ u v : Fin n, G.Adj u v →
        ∃ e ∈ L.map (edgeEntry κ), incident e u v ∧ φ e.key = edgeWeight w s(u, v) := by
  obtain ⟨-, hadj, hkey⟩ := edgeEntries_spec κ hL
  have heq : ∀ e ∈ L.map (edgeEntry κ), ∀ u v : Fin n, incident e u v →
      edgeWeight w s(u, v) = φ e.key := by
    intro e he u v hinc
    obtain ⟨d, hd, hk⟩ := hkey e he u v hinc
    rw [hk, hκ, ← hd, edgeWeight_apply]
  refine ⟨heq, fun u v h ↦ ?_⟩
  obtain ⟨-, e, he, hinc⟩ := (hadj u v).mp h
  exact ⟨e, he, hinc, (heq e he u v hinc).symm⟩

/-- The search input of a simple graph on `Fin n` from a list `L` of its edges with keys `κ`,
searching from `s` to `t`. -/
@[expose] def edgeListInput {n : Nat} {G : SimpleGraph (Fin n)} {α : Type*} (κ : G.edgeSet → α)
    (L : List G.edgeSet) (s t : Fin n) : SearchState α :=
  ⟨n, L.map (edgeEntry κ), s, t⟩

/- The canonical edge list of a simple graph on `Fin n` with keys `κ` on its edges: one entry for
every edge, in the order of `Finset.univ.toList`. -/
@[expose] noncomputable def canonicalEdges {n : Nat} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    {α : Type*} (κ : G.edgeSet → α) : List (IndexedEdge α) :=
  (Finset.univ : Finset G.edgeSet).toList.map (edgeEntry κ)

/-- The canonical search input of a simple graph on `Fin n` with real weights `w`, from `s` to
`t`: its canonical edge list keyed by the weights. -/
@[expose] noncomputable def canonicalInput {n : Nat} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (w : G.edgeSet → ℝ) (s t : Fin n) : SearchState ℝ :=
  edgeListInput w (Finset.univ : Finset G.edgeSet).toList s t

private theorem mem_univ_toList {β : Type*} [Fintype β] (b : β) :
    b ∈ (Finset.univ : Finset β).toList :=
  Finset.mem_toList.mpr (Finset.mem_univ b)

/- **The canonical edge list represents the weighted graph.** It has one entry for each edge of
`G`, with pairwise distinct ordered ends; every entry joins two vertices below `n`, the smaller one
first; two vertices are adjacent exactly when they are distinct and an entry joins them; and the
key of every entry joining two vertices is the real weight of the edge between them. -/
theorem canonicalEdges_spec {n : Nat} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (w : G.edgeSet → ℝ) :
    (canonicalEdges G w).length = Fintype.card G.edgeSet ∧
      ((canonicalEdges G w).map fun e ↦ (e.left, e.right)).Nodup ∧
      (∀ e ∈ canonicalEdges G w, e.left < e.right ∧ e.right < n) ∧
      (∀ u v : Fin n, G.Adj u v ↔ u ≠ v ∧ ∃ e ∈ canonicalEdges G w, incident e u v) ∧
      (∀ e ∈ canonicalEdges G w, ∀ u v : Fin n, incident e u v →
        edgeWeight w s(u, v) = e.key) ∧
      ∀ u v : Fin n, G.Adj u v →
        ∃ e ∈ canonicalEdges G w, incident e u v ∧ e.key = edgeWeight w s(u, v) := by
  obtain ⟨hlt, hadj, -⟩ := edgeEntries_spec w (mem_univ_toList (β := G.edgeSet))
  obtain ⟨hlen, hnd⟩ := edgeEntries_length_nodup w (mem_univ_toList (β := G.edgeSet))
    (Finset.nodup_toList _)
  obtain ⟨hw, hreal⟩ := edgeEntries_weight w (mem_univ_toList (β := G.edgeSet)) w
    (φ := id) fun _ ↦ rfl
  exact ⟨hlen, hnd, hlt, hadj, hw, hreal⟩

/- The canonical input has `n` vertices, the canonical edge list, source `s` and target `t`. -/
theorem canonicalInput_eq {n : Nat} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (w : G.edgeSet → ℝ) (s t : Fin n) : canonicalInput G w s t = ⟨n, canonicalEdges G w, s, t⟩ :=
  rfl

/- **Input-representation witness.** Every simple graph on `Fin n` with real edge weights is
represented by a list of `Fintype.card G.edgeSet` indexed edges with real keys: their endpoints
are below `n`, two vertices are adjacent exactly when they are distinct and an entry joins them,
and every entry joining two vertices has the weight of the edge between them as its key. -/
theorem exists_edgeList_input {n : Nat} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (w : G.edgeSet → ℝ) :
    ∃ edges : List (IndexedEdge ℝ), edges.length = Fintype.card G.edgeSet ∧
      (∀ e ∈ edges, e.left < n ∧ e.right < n) ∧
      (∀ u v : Fin n, G.Adj u v ↔ u ≠ v ∧ ∃ e ∈ edges, incident e u v) ∧
      ∀ e ∈ edges, ∀ u v : Fin n, incident e u v → edgeWeight w s(u, v) = e.key := by
  obtain ⟨hlen, -, hlt, hadj, hw, -⟩ := canonicalEdges_spec G w
  exact ⟨canonicalEdges G w, hlen, fun e he ↦ ⟨(hlt e he).1.trans (hlt e he).2, (hlt e he).2⟩,
    hadj, hw⟩

/-- **The executable on a list of the edges with ordered keys.** Let `L` contain every edge of a
simple graph `G` on `Fin n`, let `κ` give the edges keys in a linear order, and let a monotone `φ`
send the key of every edge to its real weight. Then `bottleneckPathLinear` on the input from `s`
to `t` returns a value exactly when `s` reaches `t` in `G`. A returned bound `β` and vertex list
give a path of `G` from `s` to `t` with that support and real bottleneck `β.map φ`, which is at
most the bottleneck of every walk from `s` to `t`. -/
theorem edgeListInput_walkBottleneck {α : Type*} [LinearOrder α] {n : Nat}
    {G : SimpleGraph (Fin n)} (κ : G.edgeSet → α) {L : List G.edgeSet} (hL : ∀ d, d ∈ L)
    (w : G.edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ) (hκ : ∀ d, φ (κ d) = w d)
    (s t : Fin n) :
    ((bottleneckPathLinear (edgeListInput κ L s t)).ret.isSome ↔ G.Reachable s t) ∧
      ∀ β path, (bottleneckPathLinear (edgeListInput κ L s t)).ret = some (β, path) →
        ∃ p : G.Walk s t, p.IsPath ∧ p.support.map Fin.val = path ∧
          walkBottleneck w p = β.map φ ∧
          ∀ q : G.Walk s t, walkBottleneck w p ≤ walkBottleneck w q := by
  obtain ⟨hlt, hadj, -⟩ := edgeEntries_spec κ hL
  obtain ⟨hw, hreal⟩ := edgeEntries_weight κ hL w hκ
  exact bottleneckPathLinear_walkBottleneck_of_adj (edgeListInput κ L s t)
    (fun e he ↦ ⟨(hlt e he).1.trans (hlt e he).2, (hlt e he).2⟩) s.isLt t.isLt G hadj w hφ
    (fun e he u v _ hinc ↦ (hw e he u v hinc).le)
    (fun u v h ↦ (hreal u v h).imp fun _ ⟨he, hinc, hk⟩ ↦ ⟨he, hinc, hk.le⟩)

/-- **The search on the canonical input.** For a simple graph `G` on `Fin n` with real
weights `w`, `bottleneckPathLinear` on the canonical input from `s` to `t` returns a value
exactly when `s` reaches `t` in `G`. A returned bound `β` and vertex list give a path of `G` from
`s` to `t` with that support and real bottleneck `β`, which is at most the bottleneck of every
walk from `s` to `t`. -/
theorem canonicalInput_walkBottleneck {n : Nat} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (w : G.edgeSet → ℝ) (s t : Fin n) :
    ((bottleneckPathLinear (canonicalInput G w s t)).ret.isSome ↔ G.Reachable s t) ∧
      ∀ β path, (bottleneckPathLinear (canonicalInput G w s t)).ret = some (β, path) →
        ∃ p : G.Walk s t, p.IsPath ∧ p.support.map Fin.val = path ∧ walkBottleneck w p = β ∧
          ∀ q : G.Walk s t, walkBottleneck w p ≤ walkBottleneck w q := by
  obtain ⟨hsome, hpath⟩ := edgeListInput_walkBottleneck w (mem_univ_toList (β := G.edgeSet)) w
    monotone_id (fun _ ↦ rfl) s t
  refine ⟨hsome, fun β path h ↦ ?_⟩
  obtain ⟨p, hp, hsupp, hβ, hopt⟩ := hpath β path h
  exact ⟨p, hp, hsupp, by rw [hβ, WithBot.map_id, id_eq], hopt⟩

/- The search on a supplied edge list has linear charged work in the vertex and list lengths.
The bound is for the search on the encoded edge list, not for obtaining the list or its keys. -/
theorem edgeListInput_work_le {α : Type*} [LinearOrder α] {n : Nat}
    {G : SimpleGraph (Fin n)} (κ : G.edgeSet → α) (L : List G.edgeSet) (s t : Fin n) :
    (bottleneckPathLinear (edgeListInput κ L s t)).time ≤ 17 * n + 13808 * L.length + 1 := by
  have hin : ∀ e ∈ (edgeListInput κ L s t).edges, e.left < n ∧ e.right < n := by
    intro e he
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
    exact ⟨(edgeEntry_lt κ d).1.trans (edgeEntry_lt κ d).2, (edgeEntry_lt κ d).2⟩
  simpa only [edgeListInput, List.length_map] using
    bottleneckPathLinear_work_le (edgeListInput κ L s t) hin s.isLt t.isLt

/-- Given the canonical edge list, the charged search bound uses the number of graph edges.
Constructing the canonical input and implementing comparisons of real numbers are not charged. -/
theorem canonicalInput_work_le {n : Nat} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (w : G.edgeSet → ℝ) (s t : Fin n) :
    (bottleneckPathLinear (canonicalInput G w s t)).time ≤
      17 * n + 13808 * Fintype.card G.edgeSet + 1 := by
  simpa [canonicalInput] using edgeListInput_work_le w (Finset.univ : Finset G.edgeSet).toList s t

end Cslib.Algorithms.Lean.BottleneckSearch

/-! ### Reindexing another vertex type

A simple graph `G` on another vertex type is searched through an isomorphism `f : G ≃g G'` with a
simple graph `G'` on `Fin n`, for example `(SimpleGraph.Iso.comap e.symm G).symm` for an
equivalence `e : V ≃ Fin n`. Edges, keys and weights are carried along the bijection
`f.mapEdgeSet` of edge sets, and vertices are numbered by `f`.
-/

namespace Cslib.Algorithms.Lean.BottleneckSearch

open Cslib.Algorithms.Lean.MinimumSpanningTree

/-- A homomorphism that keeps the weight of every edge keeps the real bottleneck of every walk. -/
private theorem walkBottleneck_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') {w : G.edgeSet → ℝ} {w' : G'.edgeSet → ℝ}
    (hw : ∀ a b, G.Adj a b → edgeWeight w' s(f a, f b) = edgeWeight w s(a, b)) {u v : V}
    (p : G.Walk u v) : walkBottleneck w' (p.map f) = walkBottleneck w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.map_cons, walkBottleneck_cons, walkBottleneck_cons, ih, hw _ _ h]

private theorem walkBottleneck_copy {V : Type*} {G H : SimpleGraph V} (w : G.edgeSet → ℝ)
    {u v u' v' : V} (p : H.Walk u v) (hu : u = u') (hv : v = v') :
    walkBottleneck w (p.copy hu hv) = walkBottleneck w p := by
  subst hu hv
  rfl

/-- Weights carried along an isomorphism keep the weight of every edge. -/
private theorem edgeWeight_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') (w : G.edgeSet → ℝ) {a b : V} (h : G.Adj a b) :
    edgeWeight (w ∘ f.mapEdgeSet.symm) s(f a, f b) = edgeWeight w s(a, b) :=
  calc edgeWeight (w ∘ f.mapEdgeSet.symm) s(f a, f b)
      = edgeWeight (w ∘ f.mapEdgeSet.symm) (f.mapEdgeSet ⟨s(a, b), h⟩).val := rfl
    _ = w ⟨s(a, b), h⟩ := by rw [edgeWeight_apply, Function.comp_apply, Equiv.symm_apply_apply]
    _ = edgeWeight w s(a, b) := (edgeWeight_apply w ⟨s(a, b), h⟩).symm

/- The search input of a simple graph `G` numbered by an isomorphism `f` with a simple graph on
`Fin n`, from a list `L` of the edges of `G` with keys `κ`, searching from `f s` to `f t`. -/
@[expose] def isoInput {α V : Type*} {n : Nat} {G : SimpleGraph V} {G' : SimpleGraph (Fin n)}
    (f : G ≃g G') (κ : G.edgeSet → α) (L : List G.edgeSet) (s t : V) : SearchState α :=
  edgeListInput (κ ∘ f.mapEdgeSet.symm) (L.map f.mapEdgeSet) (f s) (f t)

/- **The executable through a graph isomorphism.** Let `f` be an isomorphism from a simple graph
`G` on any vertex type to a simple graph on `Fin n`, let `L` contain every edge of `G`, let `κ`
give the edges keys in a linear order, and let a monotone `φ` send the key of every edge to its
real weight. Then `bottleneckPathLinear` on `isoInput f κ L s t` returns a value exactly when `s`
reaches `t` in `G`. A returned bound `β` and vertex list give a path of `G` from `s` to `t` whose
vertices, numbered by `f`, form the list, with real bottleneck `β.map φ`, which is at most the
bottleneck of every walk from `s` to `t`. -/
theorem isoInput_walkBottleneck {α : Type*} [LinearOrder α] {V : Type*} {n : Nat}
    {G : SimpleGraph V} {G' : SimpleGraph (Fin n)} (f : G ≃g G') (κ : G.edgeSet → α)
    {L : List G.edgeSet} (hL : ∀ d, d ∈ L) (w : G.edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ)
    (hκ : ∀ d, φ (κ d) = w d) (s t : V) :
    ((bottleneckPathLinear (isoInput f κ L s t)).ret.isSome ↔ G.Reachable s t) ∧
      ∀ β path, (bottleneckPathLinear (isoInput f κ L s t)).ret = some (β, path) →
        ∃ p : G.Walk s t, p.IsPath ∧ p.support.map (fun v ↦ (f v : Nat)) = path ∧
          walkBottleneck w p = β.map φ ∧
          ∀ q : G.Walk s t, walkBottleneck w p ≤ walkBottleneck w q := by
  have hL' : ∀ d, d ∈ L.map f.mapEdgeSet := fun d ↦
    List.mem_map.mpr ⟨f.mapEdgeSet.symm d, hL _, Equiv.apply_symm_apply _ _⟩
  obtain ⟨hsome, hpath⟩ := edgeListInput_walkBottleneck (κ ∘ f.mapEdgeSet.symm) hL'
    (w ∘ f.mapEdgeSet.symm) hφ (fun _ ↦ hκ _) (f s) (f t)
  have hfw : ∀ a b, G.Adj a b →
      edgeWeight (w ∘ f.mapEdgeSet.symm) s(f.toHom a, f.toHom b) = edgeWeight w s(a, b) :=
    fun _ _ h ↦ edgeWeight_iso f w h
  have hbw : ∀ a b, G'.Adj a b →
      edgeWeight w s(f.symm.toHom a, f.symm.toHom b) =
        edgeWeight (w ∘ f.mapEdgeSet.symm) s(a, b) := by
    intro a b h
    have h' := edgeWeight_iso f w (f.symm.map_adj_iff.mpr h)
    rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at h'
    exact h'.symm
  refine ⟨hsome.trans SimpleGraph.Iso.reachable_iff, fun β path h ↦ ?_⟩
  obtain ⟨p', hp', hsupp, hβ, hopt⟩ := hpath β path h
  refine ⟨(p'.map f.symm.toHom).copy (f.symm_apply_apply s) (f.symm_apply_apply t),
    (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp'.map f.symm.injective), ?_, ?_, fun q ↦ ?_⟩
  · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.map_map, ← hsupp]
    exact List.map_congr_left fun x _ ↦ congrArg Fin.val (f.apply_symm_apply x)
  · rw [walkBottleneck_copy, walkBottleneck_map _ hbw, hβ]
  · rw [walkBottleneck_copy, walkBottleneck_map _ hbw, ← walkBottleneck_map _ hfw q]
    exact hopt (q.map f.toHom)

/-- **The executable on a reindexed vertex type.** Let `e : V ≃ Fin n` number the vertices
of `G`, let `L` list every edge, and let `φ` be a monotone map from ordered keys to real
numbers with `φ (κ d) = w d` for every edge `d`. Searching the copy `G.comap e.symm` from
`e s` to `e t` succeeds exactly when `t` is reachable from `s` in `G`. A returned vertex
list, numbered by `e`, describes a simple path minimizing the largest `w`-weight among
all walks from `s` to `t`, with real bottleneck `β.map φ` for the returned bound `β`. -/
theorem equivInput_walkBottleneck {α : Type*} [LinearOrder α] {V : Type*} {n : Nat}
    {G : SimpleGraph V} (e : V ≃ Fin n) (κ : G.edgeSet → α) {L : List G.edgeSet}
    (hL : ∀ d, d ∈ L) (w : G.edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ)
    (hκ : ∀ d, φ (κ d) = w d) (s t : V) :
    ((bottleneckPathLinear (isoInput (SimpleGraph.Iso.comap e.symm G).symm κ L s t)).ret.isSome ↔
        G.Reachable s t) ∧
      ∀ β path,
        (bottleneckPathLinear (isoInput (SimpleGraph.Iso.comap e.symm G).symm κ L s t)).ret =
          some (β, path) →
        ∃ p : G.Walk s t, p.IsPath ∧ p.support.map (fun v ↦ (e v : Nat)) = path ∧
          walkBottleneck w p = β.map φ ∧
          ∀ q : G.Walk s t, walkBottleneck w p ≤ walkBottleneck w q :=
  isoInput_walkBottleneck (SimpleGraph.Iso.comap e.symm G).symm κ hL w hφ hκ s t

end Cslib.Algorithms.Lean.BottleneckSearch
