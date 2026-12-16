/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EulerianTurningCost

/-!
# Relabeling an edge-indexed multigraph

A change of vertex and edge names preserves incidence, degree, walks, and the turning cost of
any relabeled walk. The two types of name are separate, so parallel edges stay distinct. These
lemmas connect a finite typed construction to its concrete vertex and edge indices.
-/

@[expose] public section

namespace SimpleGraph.EdgeIndexedMultigraph

variable {V E W F : Type*} {M : EdgeIndexedMultigraph V E} {N : EdgeIndexedMultigraph W F}

/-- **Relabeling both vertices and edges of an edge-indexed multigraph.**
Relabeling of a multigraph by equivalences of its vertex and edge names.

Source: introduced here. -/
structure Relabeling (M : EdgeIndexedMultigraph V E) (N : EdgeIndexedMultigraph W F) where
  /-- The new name of each vertex. -/
  vertex : V ≃ W
  /-- The new name of each edge. -/
  edge : E ≃ F
  /-- The endpoints of the new edge are the new names of the original endpoints. -/
  ends_eq (e : E) : N.ends (edge e) = Sym2.map vertex (M.ends e)

namespace Relabeling

variable (r : Relabeling M N)

/- Invert the names of a relabeled multigraph. -/
def symm : Relabeling N M where
  vertex := r.vertex.symm
  edge := r.edge.symm
  ends_eq e := by
    conv_rhs => rw [← r.edge.apply_symm_apply e, r.ends_eq, Sym2.map_map]
    have h : (r.vertex.symm : W → V) ∘ (r.vertex : V → W) = id :=
      funext r.vertex.symm_apply_apply
    rw [h, Sym2.map_id, id_eq]

/- Relabeling preserves and reflects incidence. -/
@[simp]
theorem inc_iff (v : V) (e : E) : N.Inc (r.vertex v) (r.edge e) ↔ M.Inc v e := by
  change r.vertex v ∈ N.ends (r.edge e) ↔ v ∈ M.ends e
  rw [r.ends_eq, Sym2.mem_map]
  exact ⟨fun ⟨u, hu, he⟩ => r.vertex.injective he ▸ hu, fun h => ⟨v, h, rfl⟩⟩

/- At corresponding vertices the incident edge sets have the same cardinality. -/
@[simp]
theorem degree_eq (v : V) : N.degree (r.vertex v) = M.degree v := by
  rw [degree_eq_ncard_inc, degree_eq_ncard_inc]
  have h : {f | N.Inc (r.vertex v) f} = r.edge '' {e | M.Inc v e} := by
    ext f
    obtain ⟨e, rfl⟩ := r.edge.surjective f
    constructor
    · exact fun hf => ⟨e, (r.inc_iff v e).mp hf, rfl⟩
    · rintro ⟨e', he', he⟩
      exact (r.inc_iff v e).mpr (r.edge.injective he ▸ he')
  rw [h, Set.ncard_image_of_injective _ r.edge.injective]

/- Apply the new vertex and edge names to an indexed walk. -/
def walk (r : Relabeling M N) {u v : V} :
    M.IndexedWalk u v → N.IndexedWalk (r.vertex u) (r.vertex v)
  | .nil u => .nil (r.vertex u)
  | .cons e h p => .cons (r.edge e) (by rw [r.ends_eq, h, Sym2.map_mk]) (walk r p)

@[simp]
theorem walk_support {u v : V} (p : M.IndexedWalk u v) :
    (r.walk p).support = p.support.map r.vertex := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp only [walk, IndexedWalk.support_cons, ih, List.map_cons]

@[simp]
theorem walk_edges {u v : V} (p : M.IndexedWalk u v) :
    (r.walk p).edges = p.edges.map r.edge := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp only [walk, IndexedWalk.edges_cons, ih, List.map_cons]

/-- **Relabeling preserves Eulerian walks.**
The relabeled walk uses every edge exactly once if the original walk does.

Source: derived here. -/
theorem walk_isEulerian {u v : V} {p : M.IndexedWalk u v} (hp : p.IsEulerian) :
    (r.walk p).IsEulerian := by
  rw [IndexedWalk.isEulerian_iff, IndexedWalk.isTrail_iff, walk_edges]
  refine ⟨hp.1.map r.edge.injective, fun f => ?_⟩
  obtain ⟨e, rfl⟩ := r.edge.surjective f
  exact List.mem_map_of_mem (hp.2 e)

/- A turn consists of the new vertex and the pair of new edge names of an original turn. -/
theorem walk_turns {u v : V} (p : M.IndexedWalk u v) :
    (r.walk p).turns = p.turns.map (fun t => (r.vertex t.1, Sym2.map r.edge t.2)) := by
  let ep := p.edges.zip (p.edges.rotate 1)
  have hE : ((p.edges.map r.edge).zip ((p.edges.map r.edge).rotate 1)).map
      (fun t => s(t.1, t.2)) = ep.map (fun t => s(r.edge t.1, r.edge t.2)) := by
    rw [← List.map_rotate, List.zip_map, List.map_map]
    rfl
  conv_lhs => rw [IndexedWalk.turns, walk_support, walk_edges, ← List.map_tail, hE, List.zip_map]
  conv_rhs => rw [IndexedWalk.turns, List.zip_map_right, List.map_map]
  rfl

/- If corresponding turns have equal costs, every corresponding walk has equal turning cost. -/
theorem walk_turningCost {u v : V} (p : M.IndexedWalk u v) (w : TurningCosts V E)
    (w' : TurningCosts W F) (h : ∀ v s, w' (r.vertex v) (Sym2.map r.edge s) = w v s) :
    (r.walk p).turningCost w' = p.turningCost w := by
  simp only [IndexedWalk.turningCost, r.walk_turns, List.map_map, Function.comp_def, h]

/-- **Cost-preserving relabeling preserves zero-cost Eulerian circuits.**
Relabeling preserves and reflects the existence of a zero-cost Eulerian circuit.

Source: derived here. -/
theorem exists_zeroCostCircuit_iff (w : TurningCosts V E) (w' : TurningCosts W F)
    (h : ∀ v s, w' (r.vertex v) (Sym2.map r.edge s) = w v s) :
    (∃ (u : V) (p : M.IndexedWalk u u), p.IsEulerian ∧ p.turningCost w = 0) ↔
      ∃ (u : W) (p : N.IndexedWalk u u), p.IsEulerian ∧ p.turningCost w' = 0 := by
  constructor
  · rintro ⟨u, p, hp, hz⟩
    exact ⟨r.vertex u, r.walk p, r.walk_isEulerian hp, (r.walk_turningCost p w w' h).trans hz⟩
  · rintro ⟨u, p, hp, hz⟩
    have h' (v : W) (s : Sym2 F) :
        w (r.symm.vertex v) (Sym2.map r.symm.edge s) = w' v s := by
      rw [← h]
      change w' (r.vertex (r.vertex.symm v))
        (Sym2.map r.edge (Sym2.map r.edge.symm s)) = w' v s
      rw [r.vertex.apply_symm_apply, Sym2.map_map]
      have hf : (r.edge : E → F) ∘ (r.edge.symm : F → E) = id :=
        funext r.edge.apply_symm_apply
      rw [hf, Sym2.map_id, id_eq]
    exact ⟨r.symm.vertex u, r.symm.walk p, r.symm.walk_isEulerian hp,
      (r.symm.walk_turningCost p w' w h').trans hz⟩

end Relabeling

/- A walk visits both endpoints of any edge in its edge list. -/
theorem IndexedWalk.mem_support_of_inc_of_mem_edges {u v w : V} {p : M.IndexedWalk u v}
    {e : E} (hw : M.Inc w e) (he : e ∈ p.edges) : w ∈ p.support := by
  induction p with
  | nil => exact (List.not_mem_nil he).elim
  | @cons a b c e' h p ih =>
    simp only [IndexedWalk.edges_cons, List.mem_cons] at he
    rw [IndexedWalk.support_cons, List.mem_cons]
    rcases he with rfl | he
    · rw [M.inc_iff, h, Sym2.mem_iff] at hw
      have hstart : b ∈ p.support := by
        rw [← IndexedWalk.support_toWalk]
        exact p.toWalk.start_mem_support
      rcases hw with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h]; exact hstart)
    · exact Or.inr (ih he)

/-- **An Eulerian circuit connects a graph with no isolated vertices.**
When all vertices are incident to edges, any Eulerian circuit witnesses connectedness of the
underlying simple graph.

Source: derived here. -/
theorem connected_of_eulerian_no_isolated {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian)
    (hinc : ∀ v, ∃ e, M.Inc v e) : M.underlying.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable M.underlying).mpr ⟨u, ?_⟩
  intro y
  have hmem (x : V) : x ∈ p.toWalk.support := by
    obtain ⟨e, he⟩ := hinc x
    rw [IndexedWalk.support_toWalk]
    exact IndexedWalk.mem_support_of_inc_of_mem_edges he (hp.2 e)
  exact SimpleGraph.Walk.reachable_of_mem_support (hmem u) (hmem y)

end SimpleGraph.EdgeIndexedMultigraph
