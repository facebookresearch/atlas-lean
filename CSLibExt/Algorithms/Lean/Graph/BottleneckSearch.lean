/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BottleneckSearch.Work
public import CSLibExt.Algorithms.Lean.Graph.BottleneckPath
import Lean.Elab.Tactic.Omega

/-!
# Minimum-bottleneck paths by deterministic selection

An edge list on the vertices below `n` represents a simple graph on `Fin n`.
Loops are dropped and parallel edges merge. A monotone map relates the input keys
to real weights: each graph edge has the least real weight among its occurrences.
-/

public section

namespace Cslib.Algorithms.Lean.BottleneckSearch

open Cslib.Algorithms.Lean.MinimumSpanningTree

/-- The simple graph of an edge list on the vertices below `n`: loops are dropped and parallel
edges merge. -/
@[expose] def listGraph {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ e ∈ edges, incident e u v
  symm := ⟨fun _ _ ⟨hne, e, he, hinc⟩ ↦ ⟨hne.symm, e, he, incident_symm hinc⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem chain_tail_lt {α : Type*} [LinearOrder α] {n : Nat}
    {edges : List (IndexedEdge α)} (hrange : ∀ e ∈ edges, e.left < n ∧ e.right < n) {x : α} :
    ∀ {a : Nat} {l : List Nat},
      (a :: l).IsChain (fun u v ↦ ∃ e ∈ edges, e.key ≤ x ∧ incident e u v) → ∀ v ∈ l, v < n
  | _, [], _, _, hv => absurd hv List.not_mem_nil
  | _, _ :: _, hchain, v, hv => by
    obtain ⟨⟨e, he, _, hinc⟩, hrest⟩ := List.isChain_cons_cons.mp hchain
    rcases List.mem_cons.mp hv with rfl | hv
    · exact incident_right_lt (hrange e he) hinc
    · exact chain_tail_lt hrange hrest v hv

/-- A chain of the list through edges of key at most `x` without repeated vertices is a walk
in the list graph whose real bottleneck is at most `φ x`. -/
private theorem exists_walk_of_chain {α : Type*} [LinearOrder α] {n : Nat}
    {edges : List (IndexedEdge α)} (w : (listGraph n edges).edgeSet → ℝ) {φ : α → ℝ}
    (hφ : Monotone φ)
    (hle : ∀ e ∈ edges, ∀ u v : Fin n, u ≠ v → incident e u v → edgeWeight w s(u, v) ≤ φ e.key)
    (x : α) : ∀ (l : List Nat) (a : Fin n),
      (a.val :: l).IsChain (fun u v ↦ ∃ e ∈ edges, e.key ≤ x ∧ incident e u v) →
      (a.val :: l).Nodup → (∀ v ∈ l, v < n) →
      ∃ (b : Fin n) (p : (listGraph n edges).Walk a b),
        p.support.map Fin.val = a.val :: l ∧ (a.val :: l).getLast? = some b.val ∧
        walkBottleneck w p ≤ (φ x : WithBot ℝ)
  | [], a, _, _, _ => ⟨a, .nil, by simp, rfl, by simp⟩
  | v :: l, a, hchain, hnd, hlt => by
    obtain ⟨⟨e, he, hkey, hinc⟩, hrest⟩ := List.isChain_cons_cons.mp hchain
    have hv : v < n := hlt v List.mem_cons_self
    have hav : a.val ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    let v' : Fin n := ⟨v, hv⟩
    have hne : a ≠ v' := fun h ↦ hav (congrArg Fin.val h)
    have hadj : (listGraph n edges).Adj a v' := ⟨hne, e, he, hinc⟩
    obtain ⟨b, p, hsupp, hlast, hbound⟩ := exists_walk_of_chain w hφ hle x l v' hrest
      (List.nodup_cons.mp hnd).2 (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu))
    refine ⟨b, .cons hadj p, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_cons, List.map_cons, hsupp]
    · rw [List.getLast?_cons_cons]
      exact hlast
    · rw [walkBottleneck_cons]
      exact sup_le (WithBot.coe_le_coe.mpr ((hle e he a v' hne hinc).trans (hφ hkey))) hbound

/-- A nonempty walk of the list graph gives a key bound admitting a chain of the list between its
endpoints whose `φ`-image is at most the real bottleneck of the walk. -/
private theorem walk_key_bound {α : Type*} [LinearOrder α] {n : Nat}
    {edges : List (IndexedEdge α)} (w : (listGraph n edges).edgeSet → ℝ) {φ : α → ℝ}
    (hreal : ∀ u v : Fin n, (listGraph n edges).Adj u v →
      ∃ e ∈ edges, incident e u v ∧ φ e.key ≤ edgeWeight w s(u, v))
    {u v : Fin n} (q : (listGraph n edges).Walk u v) : u = v ∨
      ∃ b, Relation.ReflTransGen (JoinedAtMost edges b) u v ∧
        (φ b : WithBot ℝ) ≤ walkBottleneck w q := by
  induction q with
  | nil => exact Or.inl rfl
  | @cons u u₁ v huv q ih =>
    obtain ⟨e, he, hinc, hw⟩ := hreal _ _ huv
    rw [walkBottleneck_cons]
    have hstep : JoinedAtMost edges e.key u u₁ := ⟨e, he, le_rfl, hinc⟩
    have hedge : (φ e.key : WithBot ℝ) ≤ (edgeWeight w s(u, u₁) : WithBot ℝ) :=
      WithBot.coe_le_coe.mpr hw
    right
    rcases ih with rfl | ⟨b, hb, hbq⟩
    · exact ⟨e.key, .single hstep, le_sup_of_le_left hedge⟩
    · rcases le_total e.key b with hkb | hbk
      · exact ⟨b, Relation.ReflTransGen.head ⟨e, he, hkb, hinc⟩ hb, le_sup_of_le_right hbq⟩
      · exact ⟨e.key, Relation.ReflTransGen.head hstep (joinedAtMost_mono hbk hb),
          le_sup_of_le_left hedge⟩

/-- **A least list threshold path is an optimal simple graph walk.** Let `x` be the least key
bound admitting a chain of the list between distinct vertices `s` and `t`, and let a repetition
free list of vertices be such a chain from `s` to `t`. It is the support of a path of the list
graph from `s` to `t` with real bottleneck `φ x`, which is at most the bottleneck of every walk
of the list graph from `s` to `t`. -/
private theorem optimal_walk_of_least_chain {α : Type*} [LinearOrder α] {n : Nat}
    {edges : List (IndexedEdge α)} (hrange : ∀ e ∈ edges, e.left < n ∧ e.right < n)
    (w : (listGraph n edges).edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ)
    (hle : ∀ e ∈ edges, ∀ u v : Fin n, u ≠ v → incident e u v → edgeWeight w s(u, v) ≤ φ e.key)
    (hreal : ∀ u v : Fin n, (listGraph n edges).Adj u v →
      ∃ e ∈ edges, incident e u v ∧ φ e.key ≤ edgeWeight w s(u, v))
    {s t : Fin n} (hne : s ≠ t) {x : α} {path : List Nat}
    (hhead : path.head? = some s.val) (hlast : path.getLast? = some t.val) (hnd : path.Nodup)
    (hchain : path.IsChain (fun u v ↦ ∃ e ∈ edges, e.key ≤ x ∧ incident e u v))
    (hmin : ∀ b, Relation.ReflTransGen (JoinedAtMost edges b) s t → x ≤ b) :
    ∃ p : (listGraph n edges).Walk s t, p.IsPath ∧ p.support.map Fin.val = path ∧
      walkBottleneck w p = (φ x : WithBot ℝ) ∧
      ∀ q : (listGraph n edges).Walk s t, walkBottleneck w p ≤ walkBottleneck w q := by
  cases path with
  | nil => cases hhead
  | cons a l =>
    obtain rfl : a = s.val := Option.some.inj hhead
    obtain ⟨b, p, hsupp, hblast, hbound⟩ := exists_walk_of_chain w hφ hle x l s hchain hnd
      (chain_tail_lt hrange hchain)
    obtain rfl : b = t := Fin.ext (Option.some.inj (hblast.symm.trans hlast))
    have lower (q : (listGraph n edges).Walk s b) : (φ x : WithBot ℝ) ≤ walkBottleneck w q := by
      rcases walk_key_bound w hreal q with h | ⟨c, hc, hcq⟩
      · exact absurd h hne
      · exact (WithBot.coe_le_coe.mpr (hφ (hmin c hc))).trans hcq
    refine ⟨p, SimpleGraph.Walk.IsPath.mk' (List.Nodup.of_map Fin.val (hsupp ▸ hnd)), hsupp,
      le_antisymm hbound (lower p), fun q ↦ hbound.trans (lower q)⟩

private theorem nil_walk_of_eq {α : Type*} {n : Nat} {edges : List (IndexedEdge α)}
    (w : (listGraph n edges).edgeSet → ℝ) {a b : Fin n} (hab : a = b) :
    ∃ p : (listGraph n edges).Walk a b, p.IsPath ∧ p.support.map Fin.val = [a.val] ∧
      walkBottleneck w p = ⊥ := by
  subst hab
  exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, walkBottleneck_nil w _⟩

/-- The public bottleneck of a walk does not change when the walk is read in a larger graph. -/
private theorem walkBottleneck_mapLe {V : Type*} {G H H' : SimpleGraph V} (w : G.edgeSet → ℝ)
    (h : H ≤ H') {u v : V} (p : H.Walk u v) :
    walkBottleneck w (p.mapLe h) = walkBottleneck w p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.mapLe]
  | cons huv p ih =>
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, walkBottleneck_cons] at ih ⊢
    rw [ih]
    rfl

private theorem source_ne_target_of_counted {α : Type*} [LinearOrder α] {g : SearchState α}
    {r : α × List Nat} (h : (bottleneckPathCounted g).ret = some r) : g.source ≠ g.target := by
  intro hst
  unfold bottleneckPathCounted at h
  rw [ite_eq_left (by simp [hst])] at h
  cases h

/-- **The counted executable returns an optimal simple walk.** Let the source, target and edge
endpoints be below the vertex count, and let `w` be real weights on the list graph matching the
keys through a monotone `φ`. If `bottleneckPathCounted` returns a cutoff `x` and a vertex list,
the list is the support of a path of the list graph from the source to the target with real
bottleneck `φ x`, at most the bottleneck of every walk between them. -/
private theorem bottleneckPathCounted_walkBottleneck {α : Type*} [LinearOrder α]
    (g : SearchState α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount)
    (w : (listGraph g.vertexCount g.edges).edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ)
    (hle : ∀ e ∈ g.edges, ∀ u v : Fin g.vertexCount, u ≠ v → incident e u v →
      edgeWeight w s(u, v) ≤ φ e.key)
    (hreal : ∀ u v : Fin g.vertexCount, (listGraph g.vertexCount g.edges).Adj u v →
      ∃ e ∈ g.edges, incident e u v ∧ φ e.key ≤ edgeWeight w s(u, v))
    {x : α} {path : List Nat} (h : (bottleneckPathCounted g).ret = some (x, path)) :
    ∃ p : (listGraph g.vertexCount g.edges).Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩,
      p.IsPath ∧ p.support.map Fin.val = path ∧ walkBottleneck w p = (φ x : WithBot ℝ) ∧
      ∀ q : (listGraph g.vertexCount g.edges).Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩,
        walkBottleneck w p ≤ walkBottleneck w q := by
  have hne := source_ne_target_of_counted h
  obtain ⟨h1, h2, h3, _, hmin⟩ := bottleneckPathCounted_sound g h
  exact optimal_walk_of_least_chain hin w hφ hle hreal (fun h ↦ hne (congrArg Fin.val h)) h1 h2
    (bottleneckPathCounted_path_nodup g h) h3 hmin

/-- Reachability in the list graph is reachability through the list at some key bound. -/
private theorem listGraph_reachable_iff {α : Type*} [LinearOrder α] {n : Nat}
    {edges : List (IndexedEdge α)} (hrange : ∀ e ∈ edges, e.left < n ∧ e.right < n)
    {s t : Fin n} (hne : s ≠ t) :
    (listGraph n edges).Reachable s t ↔
      ∃ b, Relation.ReflTransGen (JoinedAtMost edges b) s t := by
  constructor
  · rintro ⟨q⟩
    have key : ∀ {u v : Fin n} (q : (listGraph n edges).Walk u v), u = v ∨
        ∃ b, Relation.ReflTransGen (JoinedAtMost edges b) u v := by
      intro u v q
      induction q with
      | nil => exact Or.inl rfl
      | @cons u u₁ v huv q ih =>
        obtain ⟨_, e, he, hinc⟩ := huv
        right
        rcases ih with rfl | ⟨b, hb⟩
        · exact ⟨e.key, .single ⟨e, he, le_rfl, hinc⟩⟩
        · rcases le_total e.key b with hkb | hbk
          · exact ⟨b, Relation.ReflTransGen.head ⟨e, he, hkb, hinc⟩ hb⟩
          · exact ⟨e.key, Relation.ReflTransGen.head ⟨e, he, le_rfl, hinc⟩
              (joinedAtMost_mono hbk hb)⟩
    rcases key q with h | h
    · exact absurd h hne
    · exact h
  · rintro ⟨b, hb⟩
    have key : ∀ y : Nat, Relation.ReflTransGen (JoinedAtMost edges b) s y →
        ∃ hy : y < n, (listGraph n edges).Reachable s ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => exact ⟨s.isLt, .rfl⟩
      | @tail y z _ hyz ih =>
        obtain ⟨hy, hsy⟩ := ih
        obtain ⟨e, he, _, hinc⟩ := hyz
        have hz := incident_right_lt (hrange e he) hinc
        refine ⟨hz, ?_⟩
        by_cases hyz' : y = z
        · subst hyz'; exact hsy
        · exact hsy.trans (SimpleGraph.Adj.reachable
            ⟨fun h ↦ hyz' (congrArg Fin.val h), e, he, hinc⟩)
    obtain ⟨_, hreach⟩ := key t hb
    exact hreach

/-- **The tie-breaking wrapper is optimal for the public bottleneck of simple graphs.** Let the
source, target and edge endpoints be below the vertex count, and let `w` be real weights on the
list graph matching the original weights through a monotone `φ`; ties and parallel edges are
allowed. The wrapper returns a value exactly when the source reaches the target in the list
graph. A returned bound `β` and vertex list give a path of the list graph from the source to
the target, with the list as support, whose real bottleneck is `φ` applied to `β`, and which
is at most the bottleneck of every walk between them. -/
private theorem bottleneckPathRefined_walkBottleneck {α : Type*} [LinearOrder α]
    (g : SearchState α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount)
    (w : (listGraph g.vertexCount g.edges).edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ)
    (hle : ∀ e ∈ g.edges, ∀ u v : Fin g.vertexCount, u ≠ v → incident e u v →
      edgeWeight w s(u, v) ≤ φ e.key)
    (hreal : ∀ u v : Fin g.vertexCount, (listGraph g.vertexCount g.edges).Adj u v →
      ∃ e ∈ g.edges, incident e u v ∧ φ e.key ≤ edgeWeight w s(u, v)) :
    ((bottleneckPathRefined g).isSome ↔
      (listGraph g.vertexCount g.edges).Reachable ⟨g.source, hs⟩ ⟨g.target, ht⟩) ∧
    ∀ β path, bottleneckPathRefined g = some (β, path) →
      ∃ p : (listGraph g.vertexCount g.edges).Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩,
        p.IsPath ∧ p.support.map Fin.val = path ∧ walkBottleneck w p = β.map φ ∧
        ∀ q : (listGraph g.vertexCount g.edges).Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩,
          walkBottleneck w p ≤ walkBottleneck w q := by
  obtain ⟨hsome, hcorrect⟩ := bottleneckPathRefined_correct g hin hs ht
  by_cases hst : g.source = g.target
  · have hres : bottleneckPathRefined g = some (⊥, [g.source]) := by
      unfold bottleneckPathRefined
      rw [ite_eq_left hst, ite_eq_left hs]
    have hfin : (⟨g.source, hs⟩ : Fin g.vertexCount) = ⟨g.target, ht⟩ := Fin.ext hst
    refine ⟨⟨fun _ ↦ hfin ▸ SimpleGraph.Reachable.refl (⟨g.source, hs⟩ : Fin g.vertexCount),
      fun _ ↦ by rw [hres]; rfl⟩, fun β path h ↦ ?_⟩
    rw [hres] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨p, hp, hsupp, hbot⟩ := nil_walk_of_eq w hfin
    exact ⟨p, hp, hsupp, by rw [hbot, WithBot.map_bot], fun q ↦ by rw [hbot]; exact bot_le⟩
  · have hne : (⟨g.source, hs⟩ : Fin g.vertexCount) ≠ ⟨g.target, ht⟩ :=
      fun h ↦ hst (congrArg Fin.val h)
    refine ⟨?_, fun β path h ↦ ?_⟩
    · rw [hsome, listGraph_reachable_iff hin hne]
      exact ⟨fun h ↦ h.resolve_left hst, Or.inr⟩
    · obtain ⟨h1, h2, h3, hmin⟩ := hcorrect β path h
      have hnd := bottleneckPathRefined_simple g hin hs ht h
      rw [bottleneckPathRefined_eq g hst] at h
      cases hb : bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ with
      | none => rw [hb] at h; cases h
      | some r =>
        obtain ⟨κ, p⟩ := r
        rw [hb] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [WithBot.map_coe]
        exact optimal_walk_of_least_chain hin w hφ hle hreal hne h1 h2 hnd.1
          (h3.imp fun _ _ ⟨e, he, hk, hinc⟩ ↦ ⟨e, he, WithBot.coe_le_coe.mp hk, hinc⟩)
          (fun b hb ↦ WithBot.coe_le_coe.mp (hmin b hb))

/-- Real weights equal to `φ` of the key of every list edge between distinct vertices satisfy
both weight hypotheses of the bridge; parallel list edges then have equal `φ`-images. -/
private theorem compatible_of_eq {α : Type*} {n : Nat} {edges : List (IndexedEdge α)}
    {w : (listGraph n edges).edgeSet → ℝ} {φ : α → ℝ}
    (hw : ∀ e ∈ edges, ∀ u v : Fin n, u ≠ v → incident e u v → edgeWeight w s(u, v) = φ e.key) :
    (∀ e ∈ edges, ∀ u v : Fin n, u ≠ v → incident e u v → edgeWeight w s(u, v) ≤ φ e.key) ∧
      ∀ u v : Fin n, (listGraph n edges).Adj u v →
        ∃ e ∈ edges, incident e u v ∧ φ e.key ≤ edgeWeight w s(u, v) :=
  ⟨fun e he u v huv hinc ↦ (hw e he u v huv hinc).le,
    fun u v ⟨huv, e, he, hinc⟩ ↦ ⟨e, he, hinc, (hw e he u v huv hinc).ge⟩⟩

/-- The wrapper theorem for any simple graph on `Fin g.vertexCount` whose adjacency is that of
the edge list, with real weights on that graph. -/
private theorem bottleneckPathRefined_walkBottleneck_of_adj {α : Type*} [LinearOrder α]
    (g : SearchState α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount)
    (G : SimpleGraph (Fin g.vertexCount))
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ e ∈ g.edges, incident e u v)
    (w : G.edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ)
    (hle : ∀ e ∈ g.edges, ∀ u v : Fin g.vertexCount, u ≠ v → incident e u v →
      edgeWeight w s(u, v) ≤ φ e.key)
    (hreal : ∀ u v : Fin g.vertexCount, G.Adj u v →
      ∃ e ∈ g.edges, incident e u v ∧ φ e.key ≤ edgeWeight w s(u, v)) :
    ((bottleneckPathRefined g).isSome ↔ G.Reachable ⟨g.source, hs⟩ ⟨g.target, ht⟩) ∧
    ∀ β path, bottleneckPathRefined g = some (β, path) →
      ∃ p : G.Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩,
        p.IsPath ∧ p.support.map Fin.val = path ∧ walkBottleneck w p = β.map φ ∧
        ∀ q : G.Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩, walkBottleneck w p ≤ walkBottleneck w q := by
  obtain rfl : G = listGraph g.vertexCount g.edges :=
    SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext (hG u v))
  exact bottleneckPathRefined_walkBottleneck g hin hs ht w hφ hle hreal

/-- Suppose the endpoints and listed edges are in range. Let `φ` be a monotone map from
keys to real weights, with each graph edge weighted by the least `φ`-image of its listed
occurrences. If the search returns a vertex list, that list represents a simple path whose
real bottleneck equals that of the path between the same endpoints in any minimum spanning
tree of the represented graph. -/
theorem bottleneckPathLinear_eq_minimum_spanning_tree {α : Type*} [LinearOrder α]
    (g : SearchState α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount)
    (w : (listGraph g.vertexCount g.edges).edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ)
    (hle : ∀ e ∈ g.edges, ∀ u v : Fin g.vertexCount, u ≠ v → incident e u v →
      edgeWeight w s(u, v) ≤ φ e.key)
    (hreal : ∀ u v : Fin g.vertexCount, (listGraph g.vertexCount g.edges).Adj u v →
      ∃ e ∈ g.edges, incident e u v ∧ φ e.key ≤ edgeWeight w s(u, v))
    {T : SimpleGraph (Fin g.vertexCount)} (hmst : IsMinimumSpanningTree w T)
    {pT : T.Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩} (hpT : pT.IsPath)
    {β : WithBot α} {path : List Nat} (h : (bottleneckPathLinear g).ret = some (β, path)) :
    ∃ p : (listGraph g.vertexCount g.edges).Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩,
      p.IsPath ∧ p.support.map Fin.val = path ∧ walkBottleneck w p = walkBottleneck w pT := by
  rw [bottleneckPathLinear_ret g hin hs ht] at h
  obtain ⟨p, hp, hsupp, _, hopt⟩ :=
    (bottleneckPathRefined_walkBottleneck g hin hs ht w hφ hle hreal).2 β path h
  have hTG := (isMinimumSpanningTree_iff.mp hmst).1
  have hmap : walkBottleneck w (pT.mapLe hTG) = walkBottleneck w pT :=
    walkBottleneck_mapLe w hTG pT
  refine ⟨p, hp, hsupp, le_antisymm ?_ (walkBottleneck_minimum_spanning_tree hmst hpT p)⟩
  exact (hopt _).trans hmap.le

/-- On an in-range edge-list representation of `G`, the algorithm reports disconnection exactly
when the target is unreachable. Every returned path represents a simple walk of minimum real
bottleneck in `G`, equal to `β.map φ` for the returned bound `β`. The map `φ` from keys to real
weights is monotone. Every real edge weight must be attained by a listed occurrence, and no
listed occurrence may be lighter than its corresponding graph edge under `φ`. -/
theorem bottleneckPathLinear_walkBottleneck_of_adj {α : Type*} [LinearOrder α]
    (g : SearchState α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount)
    (G : SimpleGraph (Fin g.vertexCount))
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ e ∈ g.edges, incident e u v)
    (w : G.edgeSet → ℝ) {φ : α → ℝ} (hφ : Monotone φ)
    (hle : ∀ e ∈ g.edges, ∀ u v : Fin g.vertexCount, u ≠ v → incident e u v →
      edgeWeight w s(u, v) ≤ φ e.key)
    (hreal : ∀ u v : Fin g.vertexCount, G.Adj u v →
      ∃ e ∈ g.edges, incident e u v ∧ φ e.key ≤ edgeWeight w s(u, v)) :
    ((bottleneckPathLinear g).ret.isSome ↔ G.Reachable ⟨g.source, hs⟩ ⟨g.target, ht⟩) ∧
    ∀ β path, (bottleneckPathLinear g).ret = some (β, path) →
      ∃ p : G.Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩,
        p.IsPath ∧ p.support.map Fin.val = path ∧ walkBottleneck w p = β.map φ ∧
        ∀ q : G.Walk ⟨g.source, hs⟩ ⟨g.target, ht⟩, walkBottleneck w p ≤ walkBottleneck w q := by
  rw [bottleneckPathLinear_ret g hin hs ht]
  exact bottleneckPathRefined_walkBottleneck_of_adj g hin hs ht G hG w hφ hle hreal

end Cslib.Algorithms.Lean.BottleneckSearch
