/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BottleneckSearch.Core
public import CSLibExt.Algorithms.Lean.Selection.MedianOfMedians.Events
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-!
# Linear work for bottleneck path search

Each recursive call removes unnecessary vertices by keeping only the source component.
This makes its vertex work proportional to the number of surviving edges.

## References

* S. Har-Peled, *Geometric Approximation Algorithms*, Chapter 33, Exercise 33.6.1,
  <https://sarielhp.org/book/chapters/frechet.pdf>.
-/

public section

namespace Cslib.Algorithms.Lean.BottleneckSearch

private def ConnectedByEdges {α : Type*} (edges : List (IndexedEdge α)) (u v : Nat) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ e ∈ edges, incident e x y) u v

/-- Keep and renumber the source component, or stop if it does not contain the target. -/
private def trimConnected {α : Type*} (g : SearchState α) : Option (SearchState α) :=
  let f := forest (adjacency g.vertexCount g.edges)
  if f.label.getD g.source 0 == f.label.getD g.target 0 then
    some (keepComponent g g.edges f.label)
  else none

private theorem exists_upper_key {α : Type*} [LinearOrder α]
    (edges : List (IndexedEdge α)) (a : α) :
    ∃ p : α, a ≤ p ∧ ∀ e ∈ edges, e.key ≤ p := by
  induction edges generalizing a with
  | nil => exact ⟨a, le_rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨p, h, hs⟩ := ih (max a e.key)
    refine ⟨p, (le_max_left _ _).trans h, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (le_max_right _ _).trans h
    · exact hs _ hv

private theorem trimConnected_none_iff {α : Type*} (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) :
    trimConnected g = none ↔ ¬ConnectedByEdges g.edges g.source g.target := by
  let f := forest (adjacency g.vertexCount g.edges)
  have spec := (forest_adjacency_labels hin).2.2.2.2 g.source g.target hs
  change (if f.label.getD g.source 0 == f.label.getD g.target 0 then
    some (keepComponent g g.edges f.label) else none) = none ↔ _
  by_cases hc : ConnectedByEdges g.edges g.source g.target
  · have heq : f.label.getD g.source 0 = f.label.getD g.target 0 := spec.mpr hc
    simp [heq, hc]
  · have hne : f.label.getD g.source 0 ≠ f.label.getD g.target 0 := fun h ↦ hc (spec.mp h)
    rw [ite_eq_right (fun he => hne (beq_iff_eq.mp he))]
    exact iff_of_true rfl hc

/-- Trimming preserves every threshold on the original endpoints, not just connectivity. -/
private theorem trimConnected_spec {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount)
    (hne : g.source ≠ g.target) {child : SearchState α} (h : trimConnected g = some child) :
    (child.source < child.vertexCount ∧ child.target < child.vertexCount ∧
      (∀ e ∈ child.edges, e.left < child.vertexCount ∧ e.right < child.vertexCount) ∧
      child.source ≠ child.target) ∧
    ∀ b, Relation.ReflTransGen (JoinedAtMost child.edges b) child.source child.target ↔
      Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target := by
  have hc : ConnectedByEdges g.edges g.source g.target := by
    by_contra hnc
    have hmiss := (trimConnected_none_iff g hin hs).mpr hnc
    rw [h] at hmiss
    cases hmiss
  have ex : ∃ e ∈ g.edges, True := by
    rcases Relation.ReflTransGen.cases_tail hc with he | ⟨_, _, e, he, _⟩
    · exact (hne he.symm).elim
    · exact ⟨e, he, trivial⟩
  obtain ⟨e, _, _⟩ := ex
  obtain ⟨p, _, hp⟩ := exists_upper_key g.edges e.key
  have hconn : Relation.ReflTransGen (JoinedAtMost g.edges p) g.source g.target := by
    apply Relation.ReflTransGen.mono _ _ _ hc
    rintro u v ⟨e, he, hinc⟩
    exact ⟨e, he, hp e he, hinc⟩
  have hfilter : (g.edges.filter (fun e ↦ decide (e.key ≤ p))) = g.edges :=
    List.filter_eq_self.mpr fun e he ↦ decide_eq_true (hp e he)
  have heq := ((forest_adjacency_labels hin).2.2.2.2 g.source g.target hs).mpr hc
  unfold trimConnected at h
  dsimp only at h
  rw [ite_eq_left (beq_iff_eq.mpr heq)] at h
  obtain rfl := Option.some.inj h
  have trimmed := keepComponent_reachable_iff g p hin hs hconn
  dsimp only at trimmed
  rw [hfilter] at trimmed
  exact ⟨⟨trimmed.1.1, trimmed.1.2.1, trimmed.1.2.2.1, trimmed.1.2.2.2 hne⟩, trimmed.2⟩

private theorem component_incident {α : Type*} {edges : List (IndexedEdge α)}
    {s t v : Nat} (hst : ConnectedByEdges edges s t) (hne : s ≠ t)
    (hsv : ConnectedByEdges edges s v) :
    ∃ u, ConnectedByEdges edges s u ∧ ∃ e ∈ edges, incident e u v := by
  rcases Relation.ReflTransGen.cases_tail hsv with he | ⟨u, hu, e, he, hi⟩
  · subst v
    have hts : ConnectedByEdges edges t s := by
      change Relation.ReflTransGen (fun u v ↦ ∃ e ∈ edges, incident e u v) s t at hst
      change Relation.ReflTransGen (fun u v ↦ ∃ e ∈ edges, incident e u v) t s
      refine Relation.ReflTransGen.mono ?_ t s (Relation.ReflTransGen.swap t s hst)
      rintro u v ⟨e, he, hi⟩
      exact ⟨e, he, incident_symm hi⟩
    rcases Relation.ReflTransGen.cases_tail hts with he | ⟨u, hu, e, he, hi⟩
    · exact (hne he).elim
    · exact ⟨u, hst.trans hu, e, he, hi⟩
  · exact ⟨u, hu, e, he, hi⟩

private theorem kept_vertex_incident {α : Type*} (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (hne : g.source ≠ g.target)
    (hconn : ConnectedByEdges g.edges g.source g.target) :
    let f := forest (adjacency g.vertexCount g.edges)
    let child := keepComponent g g.edges f.label
    ∀ i < child.vertexCount, ∃ e ∈ child.edges, i = e.left ∨ i = e.right := by
  intro f child i hi
  let c := f.label.getD g.source 0
  let st := compact f.label c
  have hs0 := compact_spec f.label c
  have hlsize : f.label.size = g.vertexCount := (forest_adjacency_labels hin).1
  have hreach := (forest_adjacency_labels hin).2.2.2.2 g.source
  have hi' : i < st.1 := hi
  obtain ⟨v, hv⟩ := hs0.onto i hi'
  obtain ⟨hv0, hv1⟩ := (hs0.mem v).mp ⟨i, hv⟩
  have hvn : v < g.vertexCount := hlsize ▸ hv0
  have hcv : ConnectedByEdges g.edges g.source v := (hreach v hs).mp hv1.symm
  obtain ⟨u, hcu, e, he, hinc⟩ := component_incident hconn hne hcv
  have hu := incident_left_lt (hin e he) hinc
  obtain ⟨j, hj⟩ := (hs0.mem u).mpr ⟨hlsize.symm ▸ hu, ((hreach u hs).mpr hcu).symm⟩
  change ∃ e' : IndexedEdge α, e' ∈ g.edges.filterMap (fun e0 ↦
    match st.2.getD e0.left none, st.2.getD e0.right none with
    | some u', some v' => some (IndexedEdge.mk u' v' e0.key)
    | _, _ => none) ∧ (i = e'.left ∨ i = e'.right)
  rcases hinc with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
  · refine ⟨⟨j, i, e.key⟩, List.mem_filterMap.mpr ⟨e, he, ?_⟩, Or.inr rfl⟩
    have hl : st.2.getD e.left none = some j := hu0 ▸ hj
    have hr : st.2.getD e.right none = some i := hv0 ▸ hv
    rw [hl, hr]
  · refine ⟨⟨i, j, e.key⟩, List.mem_filterMap.mpr ⟨e, he, ?_⟩, Or.inl rfl⟩
    have hl : st.2.getD e.left none = some i := hv0 ▸ hv
    have hr : st.2.getD e.right none = some j := hu0 ▸ hj
    rw [hl, hr]

private def edgeEndpoints {α : Type*} (edges : List (IndexedEdge α)) : List Nat :=
  edges.flatMap (fun e ↦ [e.left, e.right])

private theorem edgeEndpoints_length {α : Type*} (edges : List (IndexedEdge α)) :
    (edgeEndpoints edges).length = 2 * edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [edgeEndpoints, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *
    omega

/-- Every retained vertex occurs on an edge, so trimming bounds the vertex count
by twice the number of retained edges. -/
private theorem trimConnected_vertices_le {α : Type*} (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (hne : g.source ≠ g.target)
    {child : SearchState α} (h : trimConnected g = some child) :
    child.vertexCount ≤ 2 * child.edges.length := by
  have hc : ConnectedByEdges g.edges g.source g.target := by
    by_contra hnc
    have hmiss := (trimConnected_none_iff g hin hs).mpr hnc
    rw [h] at hmiss
    cases hmiss
  have hh := ((forest_adjacency_labels hin).2.2.2.2 g.source g.target hs).mpr hc
  unfold trimConnected at h
  dsimp only at h
  rw [ite_eq_left (beq_iff_eq.mpr hh)] at h
  obtain rfl := Option.some.inj h
  have hinc := kept_vertex_incident g hin hs hne hc
  let child := keepComponent g g.edges (forest (adjacency g.vertexCount g.edges)).label
  have hsub : List.range child.vertexCount ⊆ edgeEndpoints child.edges := by
    intro i hi
    obtain ⟨e, he, hm⟩ := hinc i (List.mem_range.mp hi)
    exact List.mem_flatMap.mpr ⟨e, he, by simp [hm]⟩
  have hlen := List.nodup_range.length_le_of_subset hsub
  rw [List.length_range, edgeEndpoints_length] at hlen
  exact hlen

private theorem trimConnected_keys_sublist {α : Type*} {g child : SearchState α}
    (h : trimConnected g = some child) :
    List.Sublist (child.edges.map IndexedEdge.key) (g.edges.map IndexedEdge.key) := by
  unfold trimConnected at h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h
    exact keepComponent_keys_sublist _ _ _
  · cases h

/-- Run one median reduction, then trim its source component before recursing. -/
private def searchTrimmed {α : Type*} [LinearOrder α] : Nat → SearchState α → TimeM Nat (Option α)
  | 0, _ => pure none
  | fuel + 1, g =>
    match g.edges with
    | [] => pure none
    | [e] => pure (
      if (e.left == g.source && e.right == g.target) ||
          (e.right == g.source && e.left == g.target) then some e.key else none)
    | e₁ :: e₂ :: rest => do
      let keys := (e₁ :: e₂ :: rest).map IndexedEdge.key
      let median ← TimeM.medianOfMedians keys ((keys.length - 1) / 2)
      match median with
      | none => return none
      | some pivot =>
        let low ← filterComparisons (fun e ↦ decide (e.key ≤ pivot)) g.edges
        let high ← filterComparisons (fun e ↦ decide (pivot < e.key)) g.edges
        match trimConnected (reduceRound g low high) with
        | none => return none
        | some child =>
          if 3 * child.edges.length ≤ 2 * g.edges.length then
            searchTrimmed fuel child else pure none

private theorem searchTrimmed_sound {α : Type*} [LinearOrder α] (fuel : Nat) :
    ∀ g : SearchState α, (∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) →
    g.source < g.vertexCount → g.target < g.vertexCount → g.source ≠ g.target →
    ∀ x, (searchTrimmed fuel g).ret = some x →
      Relation.ReflTransGen (JoinedAtMost g.edges x) g.source g.target ∧
        ∀ b, Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target → x ≤ b := by
  induction fuel with
  | zero =>
    intro g _ _ _ _ x h
    simp [searchTrimmed] at h
  | succ fuel ih =>
    intro g hin hs ht hne x h
    cases he : g.edges with
    | nil => simp [searchTrimmed, he] at h
    | cons e rest =>
      cases rest with
      | nil =>
        simp only [searchTrimmed, he, TimeM.ret_pure] at h
        split at h
        · rename_i hc
          obtain rfl := Option.some.inj h
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨.single ⟨e, List.mem_singleton_self e, le_rfl, hc⟩,
            fun b hb ↦ single_edge_bound hne hb⟩
        · cases h
      | cons e₂ rest =>
        simp only [searchTrimmed, he, TimeM.ret_bind] at h
        split at h
        · simp at h
        · rename_i p _
          simp only [filterComparisons, TimeM.ret_bind] at h
          rw [← he] at h ⊢
          split at h
          · simp at h
          · rename_i child htrim
            split at h
            · obtain ⟨⟨hrs, hrt, hre, hrne⟩, hr⟩ := reduceRound_reachable_iff g p hin hs ht
              obtain ⟨⟨hcs, hct, hce, hcne⟩, hh⟩ :=
                trimConnected_spec _ hre hrs (hrne hne) htrim
              obtain ⟨hx, hmin⟩ := ih _ hce hcs hct hcne x h
              exact ⟨(hr x).mp ((hh x).mp hx), fun b hb ↦ hmin b ((hh b).mpr ((hr b).mpr hb))⟩
            · simp at h

private theorem searchTrimmed_complete {α : Type*} [LinearOrder α] (fuel : Nat) :
    ∀ g : SearchState α, (∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) →
    g.source < g.vertexCount → g.target < g.vertexCount → g.source ≠ g.target →
    (g.edges.map IndexedEdge.key).Nodup → g.edges.length < fuel →
    ∀ b, Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target →
      ∃ x, (searchTrimmed fuel g).ret = some x := by
  induction fuel with
  | zero => intro g _ _ _ _ _ hz; exact (Nat.not_lt_zero _ hz).elim
  | succ fuel ih =>
    intro g hin hs ht hne hd hlen b hb
    cases he : g.edges with
    | nil =>
      rw [he] at hb
      rcases Relation.ReflTransGen.cases_tail hb with h | ⟨_, _, e, hz, _⟩
      · exact (hne h.symm).elim
      · cases hz
    | cons e rest =>
      cases rest with
      | nil =>
        rw [he] at hb
        have hinc := single_edge_joins hb hne
        refine ⟨e.key, ?_⟩
        simp only [searchTrimmed, he, TimeM.ret_pure]
        apply ite_eq_left
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact hinc
      | cons e₂ rest =>
        have hm : 2 ≤ g.edges.length := by rw [he]; simp
        obtain ⟨p, hp⟩ := TimeM.medianOfMedians_exists (g.edges.map IndexedEdge.key)
          ((g.edges.length - 1) / 2) (by rw [List.length_map]; omega)
        obtain ⟨hshrink, hdr⟩ := reduceRound_shrinks g hm hd p hp
        obtain ⟨⟨hrs, hrt, hre, hrne⟩, hr⟩ := reduceRound_reachable_iff g p hin hs ht
        let raw := reduceRound g (g.edges.filter (fun e ↦ decide (e.key ≤ p)))
          (g.edges.filter (fun e ↦ decide (p < e.key)))
        have hraw : Relation.ReflTransGen (JoinedAtMost raw.edges b) raw.source raw.target :=
          (hr b).mpr hb
        have hconn : ConnectedByEdges raw.edges raw.source raw.target := by
          apply Relation.ReflTransGen.mono _ _ _ hraw
          rintro u v ⟨a, ha, _, hv⟩
          exact ⟨a, ha, hv⟩
        obtain ⟨child, htrim⟩ : ∃ child, trimConnected raw = some child := by
          cases hc : trimConnected raw with
          | none => exact ((trimConnected_none_iff raw hre hrs).mp hc hconn).elim
          | some q => exact ⟨q, rfl⟩
        obtain ⟨⟨hcs, hct, hce, hcne⟩, hc⟩ := trimConnected_spec raw hre hrs (hrne hne) htrim
        have hk := trimConnected_keys_sublist htrim
        have hle : child.edges.length ≤ raw.edges.length := by
          simpa only [List.length_map] using hk.length_le
        change 3 * raw.edges.length ≤ 2 * g.edges.length at hshrink
        obtain ⟨x, hx⟩ := ih child hce hcs hct hcne (hdr.sublist hk) (by omega) b ((hc b).mpr hraw)
        refine ⟨x, ?_⟩
        simp only [searchTrimmed, he, TimeM.ret_bind]
        rw [← he, List.length_map, hp]
        simp only [filterComparisons, TimeM.ret_bind]
        change (match trimConnected raw with
          | none => pure none
          | some q => if 3 * q.edges.length ≤ 2 * g.edges.length then searchTrimmed fuel q
            else pure none).ret = some x
        rw [htrim]
        change (if 3 * child.edges.length ≤ 2 * g.edges.length then searchTrimmed fuel child
          else pure none).ret = some x
        rw [ite_eq_left (by omega)]
        exact hx

private def scanCharge (adj : Array (List Nat)) (u : Nat) : Nat :=
  1 + (adj.getD u []).length

private def worklistCharge (adj : Array (List Nat)) (todo : List Nat) : Nat :=
  (todo.map (scanCharge adj)).sum

private theorem label_getD_set! (l : Array Nat) (i x d : Nat) (w : Nat) :
    (l.set! i x).getD w d = if i = w ∧ i < l.size then x else l.getD w d := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = w
  · subst h; by_cases hb : i < l.size <;> simp [hb]
  · simp [h]

private def unlabeledCharge (adj : Array (List Nat)) (labels : Array Nat) : Nat :=
  ((Finset.range labels.size).filter (fun v ↦ labels.getD v 0 = 0)).sum (scanCharge adj)

private theorem unlabeledCharge_set (adj : Array (List Nat)) {l : Array Nat} {v c : Nat}
    (hv : v < l.size) (h0 : l.getD v 0 = 0) (hc : c ≠ 0) :
    unlabeledCharge adj (l.set! v c) + scanCharge adj v = unlabeledCharge adj l := by
  have hset : ((Finset.range (l.set! v c).size).filter fun w ↦ (l.set! v c).getD w 0 = 0) =
      ((Finset.range l.size).filter fun w ↦ l.getD w 0 = 0).erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, label_getD_set!,
      Array.size_set!]
    by_cases hw : v = w
    · subst hw; simp [hv, hc]
    · simp [hw, Ne.symm hw]
  have hmem : v ∈ (Finset.range l.size).filter fun w ↦ l.getD w 0 = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, h0⟩
  unfold unlabeledCharge
  rw [hset, Finset.sum_erase_add _ _ hmem]

private theorem unlabeledCharge_replicate (adj : Array (List Nat)) (n : Nat) :
    unlabeledCharge adj (Array.replicate n 0) = (Finset.range n).sum (scanCharge adj) := by
  unfold unlabeledCharge
  rw [Array.size_replicate]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨And.left, fun hv ↦ ⟨hv, ?_⟩⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hv,
    Option.getD_some]

private theorem discover_charge (adj : Array (List Nat)) {u c : Nat} (hc : c ≠ 0)
    (todo ns : List Nat) (f : Forest) (hns : ∀ v ∈ ns, v < f.label.size) :
    let q := ns.foldl (discover c u) (todo, f)
    worklistCharge adj q.1 + unlabeledCharge adj q.2.label =
      worklistCharge adj todo + unlabeledCharge adj f.label := by
  induction ns generalizing todo f with
  | nil => rfl
  | cons v vs ih =>
    dsimp only [List.foldl_cons]
    have hv := hns v List.mem_cons_self
    by_cases h0 : f.label.getD v 0 = 0
    · rw [discover_zero h0]
      let f' : Forest := { f with label := f.label.set! v c, parent := f.parent.set! v u }
      have ok : ∀ w ∈ vs, w < f'.label.size := by
        intro w hw
        change w < (f.label.set! v c).size
        rw [Array.size_set!]
        exact hns w (List.mem_cons_of_mem _ hw)
      change worklistCharge adj (vs.foldl (discover c u) (v :: todo, f')).1 +
        unlabeledCharge adj (vs.foldl (discover c u) (v :: todo, f')).2.label = _
      rw [ih (v :: todo) f' ok]
      have M := unlabeledCharge_set adj hv h0 hc
      change unlabeledCharge adj f'.label + scanCharge adj v = _ at M
      change scanCharge adj v + worklistCharge adj todo + unlabeledCharge adj f'.label = _
      omega
    · rw [discover_ne_zero h0]
      exact ih _ _ (fun w hw ↦ hns w (List.mem_cons_of_mem _ hw))

/-- The component exploration, counting each worklist pop and each inspected adjacency entry. -/
private def exploreCounted (adj : Array (List Nat)) (c : Nat) :
    Nat → List Nat → Forest → Forest × Nat
  | 0, _, f => (f, 0)
  | _ + 1, [], f => (f, 0)
  | fuel + 1, u :: todo, f =>
    let (todo', f') := (adj.getD u []).foldl (discover c u) (todo, f)
    let rest := exploreCounted adj c fuel todo' f'
    (rest.1, scanCharge adj u + rest.2)

private theorem exploreCounted_ret (adj : Array (List Nat)) (c fuel : Nat)
    (todo : List Nat) (f : Forest) :
    (exploreCounted adj c fuel todo f).1 = explore adj c fuel todo f := by
  induction fuel generalizing todo f with
  | zero => rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons u todo =>
      rw [exploreCounted, explore]
      generalize List.foldl (discover c u) (todo, f) (adj.getD u []) = st
      rcases st with ⟨todo', f'⟩
      exact ih todo' f'

/-- Pushing an unlabelled vertex transfers its charge from the reserve to the worklist;
consuming a worklist entry pays for its pop and all of its incident scans. -/
private theorem exploreCounted_charge (adj : Array (List Nat)) {c : Nat} (hc : c ≠ 0)
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (fuel : Nat) (todo : List Nat)
    (f : Forest) (hn : f.label.size = adj.size) :
    let q := exploreCounted adj c fuel todo f
    q.2 + unlabeledCharge adj q.1.label ≤
      worklistCharge adj todo + unlabeledCharge adj f.label := by
  induction fuel generalizing todo f with
  | zero =>
    simpa only [exploreCounted, Nat.zero_add] using
      (Nat.le_add_left (unlabeledCharge adj f.label) (worklistCharge adj todo))
  | succ fuel ih =>
    cases todo with
    | nil => simp [exploreCounted, worklistCharge]
    | cons u todo =>
      let ns := adj.getD u []
      have hns : ∀ v ∈ ns, v < f.label.size := fun v hv ↦ hn ▸ hr u v hv
      have hsize := (fold_discover_spec (u := u) hc ns todo f hns).size.trans hn
      have hbal := discover_charge adj hc (u := u) todo ns f hns
      let q := ns.foldl (discover c u) (todo, f)
      have ih' := ih q.1 q.2 hsize
      change scanCharge adj u + (exploreCounted adj c fuel q.1 q.2).2 +
          unlabeledCharge adj (exploreCounted adj c fuel q.1 q.2).1.label ≤
        (scanCharge adj u + worklistCharge adj todo) + unlabeledCharge adj f.label
      dsimp only at ih'
      change worklistCharge adj q.1 + unlabeledCharge adj q.2.label =
        worklistCharge adj todo + unlabeledCharge adj f.label at hbal
      omega

private def forestCountedStep (adj : Array (List Nat)) (acc : Forest × Nat) (s : Nat) :
    Forest × Nat :=
  let f := acc.1
  if f.label.getD s 0 == 0 then
    let c := f.count + 1
    let q := exploreCounted adj c adj.size [s] { f with label := f.label.set! s c, count := c }
    (q.1, acc.2 + 1 + q.2)
  else (f, acc.2 + 1)

private def forestCounted (adj : Array (List Nat)) : Forest × Nat :=
  (List.range' 0 adj.size).foldl (forestCountedStep adj)
    (⟨Array.replicate adj.size 0, Array.replicate adj.size adj.size, 0⟩, 0)

private theorem forestCountedStep_ret (adj : Array (List Nat)) (acc : Forest × Nat) (u : Nat) :
    (forestCountedStep adj acc u).1 = forestStep adj acc.1 u := by
  by_cases h : (acc.1.label.getD u 0 == 0) = true
  · simp only [forestCountedStep, forestStep, ite_eq_left h, exploreCounted_ret]
  · simp only [forestCountedStep, forestStep, ite_eq_right h]

private theorem forestCounted_ret (adj : Array (List Nat)) :
    (forestCounted adj).1 = forest adj := by
  rw [forest_eq_foldl]
  unfold forestCounted
  generalize List.range' 0 adj.size = xs
  suffices h : ∀ (xs : List Nat) (r : Forest × Nat),
      (xs.foldl (forestCountedStep adj) r).1 = xs.foldl (forestStep adj) r.1 from h _ _
  intro xs r
  induction xs generalizing r with
  | nil => rfl
  | cons u xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, forestCountedStep_ret]

private theorem exploreCounted_label_size (adj : Array (List Nat)) {c : Nat} (hc : c ≠ 0)
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (fuel : Nat) (todo : List Nat)
    (f : Forest) (hn : f.label.size = adj.size) :
    (exploreCounted adj c fuel todo f).1.label.size = adj.size := by
  induction fuel generalizing todo f with
  | zero => exact hn
  | succ fuel ih =>
    cases todo with
    | nil => exact hn
    | cons u todo =>
      let ns := adj.getD u []
      let q := ns.foldl (discover c u) (todo, f)
      have hns : ∀ v ∈ ns, v < f.label.size := fun v hv ↦ hn ▸ hr u v hv
      have hsize : q.2.label.size = adj.size :=
        (fold_discover_spec (u := u) hc ns todo f hns).size.trans hn
      exact ih q.1 q.2 hsize

/-- Let `l` have one label per vertex and let every adjacency entry be a vertex. If the source
`s < adj.size` has label `0` in `l`, then after setting its label to `c ≠ 0`, the event count of
the counted exploration from `[s]` plus the remaining unlabelled charge is at most the
unlabelled charge of `l` before labelling. -/
private theorem exploreCounted_source_charge (adj : Array (List Nat)) {c : Nat} (hc : c ≠ 0)
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (fuel : Nat) {l : Array Nat} {s : Nat}
    (parent : Array Nat) (count : Nat) (hn : l.size = adj.size) (hs : s < adj.size)
    (hz : l.getD s 0 = 0) :
    let q := exploreCounted adj c fuel [s] ⟨l.set! s c, parent, count⟩
    q.2 + unlabeledCharge adj q.1.label ≤ unlabeledCharge adj l := by
  have pay := unlabeledCharge_set adj (hn ▸ hs) hz hc
  have h := exploreCounted_charge adj hc hr fuel [s] ⟨l.set! s c, parent, count⟩
    ((Array.size_set! ..).trans hn)
  dsimp only at h ⊢
  simp only [worklistCharge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at h
  omega

private theorem forestCountedStep_charge (adj : Array (List Nat))
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (acc : Forest × Nat) (s : Nat)
    (hn : acc.1.label.size = adj.size) (hs : s < adj.size) :
    let q := forestCountedStep adj acc s
    q.1.label.size = adj.size ∧ q.2 + unlabeledCharge adj q.1.label ≤
      acc.2 + 1 + unlabeledCharge adj acc.1.label := by
  unfold forestCountedStep
  dsimp only
  by_cases hu : acc.1.label.getD s 0 = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hu)]
    let c := acc.1.count + 1
    let f := { acc.1 with label := acc.1.label.set! s c, count := c }
    have hc : c ≠ 0 := Nat.succ_ne_zero _
    have hn' : f.label.size = adj.size := (Array.size_set! ..).trans hn
    refine ⟨exploreCounted_label_size adj hc hr _ _ _ hn', ?_⟩
    have h := exploreCounted_source_charge adj hc hr adj.size acc.1.parent c hn hs hu
    let next := exploreCounted adj c adj.size [s] f
    change next.2 + unlabeledCharge adj next.1.label ≤ unlabeledCharge adj acc.1.label at h
    change acc.2 + 1 + next.2 + unlabeledCharge adj next.1.label ≤ _
    omega
  · rw [ite_eq_right (fun p ↦ hu (beq_iff_eq.mp p))]
    exact ⟨hn, le_rfl⟩

private theorem forestCounted_fold_charge (adj : Array (List Nat))
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (xs : List Nat) (r : Forest × Nat)
    (hn : r.1.label.size = adj.size) (hx : ∀ s ∈ xs, s < adj.size) :
    let q := xs.foldl (forestCountedStep adj) r
    q.2 + unlabeledCharge adj q.1.label ≤ r.2 + xs.length + unlabeledCharge adj r.1.label := by
  induction xs generalizing r with
  | nil => simp
  | cons u us ih =>
    let q := forestCountedStep adj r u
    have h := forestCountedStep_charge adj hr r u hn (hx u List.mem_cons_self)
    change q.1.label.size = adj.size ∧ q.2 + unlabeledCharge adj q.1.label ≤
      r.2 + 1 + unlabeledCharge adj r.1.label at h
    have hv := ih q h.1 (fun s hs ↦ hx s (List.mem_cons_of_mem _ hs))
    change (us.foldl (forestCountedStep adj) q).2 +
        unlabeledCharge adj (us.foldl (forestCountedStep adj) q).1.label ≤
      r.2 + (us.length + 1) + unlabeledCharge adj r.1.label
    dsimp only at hv
    omega

/-- The scan charges of the vertices `0, …, n - 1` sum to `n` plus the total length of their
adjacency lists. -/
private theorem sum_scanCharge (adj : Array (List Nat)) (n : Nat) :
    (Finset.range n).sum (scanCharge adj) =
      n + (Finset.range n).sum (fun u ↦ (adj.getD u []).length) := by
  unfold scanCharge
  simpa only [Finset.card_range, Nat.nsmul_eq_mul, Nat.mul_one] using
    (Finset.card_nsmul_add_sum (s := Finset.range n) (b := (1 : Nat))
      (f := fun u ↦ (adj.getD u []).length)).symm

/-- The counted forest uses at most two events per vertex plus one per adjacency entry. -/
private theorem forestCounted_work_le (adj : Array (List Nat))
    (hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size) :
    (forestCounted adj).2 ≤ 2 * adj.size +
      (Finset.range adj.size).sum (fun u ↦ (adj.getD u []).length) := by
  let init : Forest × Nat := ⟨⟨Array.replicate adj.size 0,
    Array.replicate adj.size adj.size, 0⟩, 0⟩
  have h := forestCounted_fold_charge adj hr (List.range' 0 adj.size) init
    (Array.size_replicate ..) (by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hu
      simpa only [Nat.zero_add, Nat.one_mul] using hi)
  change (forestCounted adj).2 + unlabeledCharge adj (forestCounted adj).1.label ≤
    0 + (List.range' 0 adj.size).length + unlabeledCharge adj (Array.replicate adj.size 0) at h
  rw [unlabeledCharge_replicate, sum_scanCharge, List.length_range'] at h
  omega

private def adjacencyEntries (adj : Array (List Nat)) : Nat :=
  (Finset.range adj.size).sum (fun u ↦ (adj.getD u []).length)

private theorem adjacencyEntries_modify (adj : Array (List Nat)) (i a : Nat)
    (hi : i < adj.size) :
    adjacencyEntries (adj.modify i (a :: ·)) = adjacencyEntries adj + 1 := by
  unfold adjacencyEntries
  rw [Array.size_modify]
  have expand (u : Nat) : ((adj.modify i (a :: ·)).getD u []).length =
      (adj.getD u []).length + if i = u then 1 else 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases h : i = u
    · subst u
      simp [Array.getElem?_eq_some_getElem adj _ hi]
    · simp [h]
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hi)]

private theorem addToAdjacency_entries {α : Type*} (adj : Array (List Nat))
    (e : IndexedEdge α) (h : e.left < adj.size ∧ e.right < adj.size) :
    adjacencyEntries (addToAdjacency adj e) = adjacencyEntries adj + 2 := by
  unfold addToAdjacency
  rw [adjacencyEntries_modify _ _ _ (by simpa using h.2), adjacencyEntries_modify _ _ _ h.1]

private theorem foldl_adjacency_entries {α : Type*} (edges : List (IndexedEdge α))
    (adj : Array (List Nat)) (h : ∀ e ∈ edges, e.left < adj.size ∧ e.right < adj.size) :
    adjacencyEntries (edges.foldl addToAdjacency adj) =
      adjacencyEntries adj + 2 * edges.length := by
  induction edges generalizing adj with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by
      intro v hv
      simpa [addToAdjacency] using h v (List.mem_cons_of_mem _ hv)),
      addToAdjacency_entries _ _ (h _ List.mem_cons_self)]
    simp only [List.length_cons]
    omega

private theorem adjacency_entries {α : Type*} (n : Nat) (edges : List (IndexedEdge α))
    (h : ∀ e ∈ edges, e.left < n ∧ e.right < n) :
    adjacencyEntries (adjacency n edges) = 2 * edges.length := by
  unfold adjacency
  rw [foldl_adjacency_entries _ _ (by intro e he; simpa using h e he)]
  have empty : adjacencyEntries (Array.replicate n ([] : List Nat)) = 0 := by
    unfold adjacencyEntries
    simp only [Array.size_replicate]
    apply Finset.sum_eq_zero
    intro i hi
    have hn := Finset.mem_range.mp hi
    simp [Array.getD_eq_getD_getElem?, hn]
  rw [empty, Nat.zero_add]

private theorem forestCounted_edge_work_le {α : Type*} (n : Nat) (edges : List (IndexedEdge α))
    (hin : ∀ e ∈ edges, e.left < n ∧ e.right < n) :
    (forestCounted (adjacency n edges)).2 ≤ 2 * n + 2 * edges.length := by
  have hs := adjacency_size n edges
  have hr (u v : Nat) (hv : v ∈ (adjacency n edges).getD u []) :
      v < (adjacency n edges).size := by
    obtain ⟨e, he, hinc⟩ := incident_of_mem_adjacency edges hv
    exact hs.symm ▸ incident_right_lt (hin e he) hinc
  have h := forestCounted_work_le (adjacency n edges) hr
  change (forestCounted (adjacency n edges)).2 ≤
    2 * (adjacency n edges).size + adjacencyEntries (adjacency n edges) at h
  rw [hs, adjacency_entries _ _ hin] at h
  exact h

private def foldCharged {α β : Type*} (step : β → α → β × Nat)
    (xs : List α) (start : β × Nat) : β × Nat :=
  xs.foldl (fun acc x ↦ let next := step acc.1 x; (next.1, acc.2 + next.2)) start

private theorem foldCharged_ret {α β : Type*} (step : β → α → β × Nat)
    (xs : List α) (start : β × Nat) :
    (foldCharged step xs start).1 = xs.foldl (fun st x ↦ (step st x).1) start.1 := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    change (foldCharged step xs ((step start.1 x).1, start.2 + (step start.1 x).2)).1 = _
    rw [ih]
    rfl

private theorem foldCharged_work_le {α β : Type*} (step : β → α → β × Nat)
    (xs : List α) (start : β × Nat) (k : Nat) (h : ∀ st x, (step st x).2 ≤ k) :
    (foldCharged step xs start).2 ≤ start.2 + k * xs.length := by
  induction xs generalizing start with
  | nil => simp [foldCharged]
  | cons x xs ih =>
    have hh := ih ((step start.1 x).1, start.2 + (step start.1 x).2)
    have hx := h start.1 x
    change (foldCharged step xs ((step start.1 x).1, start.2 + (step start.1 x).2)).2 ≤ _
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    dsimp only at hh
    omega

/-- Initializing an adjacency slot costs one unit; processing an edge costs two insertions. -/
private def adjacencyCounted {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) :
    Array (List Nat) × Nat :=
  foldCharged (fun adj e ↦ (addToAdjacency adj e, 2)) edges (Array.replicate n [], n)

private theorem adjacencyCounted_ret {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) :
    (adjacencyCounted n edges).1 = adjacency n edges :=
  foldCharged_ret ..

private theorem adjacencyCounted_work_le {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) :
    (adjacencyCounted n edges).2 ≤ n + 2 * edges.length :=
  foldCharged_work_le _ _ _ 2 (fun _ _ ↦ le_rfl)

private def compactCountedStep (labels : Array Nat) (c : Nat) (st : Nat × Array (Option Nat))
    (v : Nat) : (Nat × Array (Option Nat)) × Nat :=
  if labels.getD v 0 == c then ((st.1 + 1, st.2.set! v (some st.1)), 2) else (st, 1)

/-- One charge per initialized slot, inspected label, and successful remapping write. -/
private def compactCounted (labels : Array Nat) (c : Nat) : (Nat × Array (Option Nat)) × Nat :=
  foldCharged (compactCountedStep labels c) (List.range' 0 labels.size)
    ((0, Array.replicate labels.size none), labels.size)

private theorem compactCounted_ret (labels : Array Nat) (c : Nat) :
    (compactCounted labels c).1 = compact labels c := by
  rw [compact_eq_foldl, compactCounted, foldCharged_ret]
  have h : (fun st v ↦ (compactCountedStep labels c st v).1) = compactStep labels c := by
    funext st v
    unfold compactCountedStep compactStep
    split <;> rfl
  rw [h]

private theorem compactCounted_work_le (labels : Array Nat) (c : Nat) :
    (compactCounted labels c).2 ≤ 3 * labels.size := by
  have h := foldCharged_work_le (compactCountedStep labels c) (List.range' 0 labels.size)
    ((0, Array.replicate labels.size none), labels.size) 2
      (fun st v ↦ by unfold compactCountedStep; split <;> dsimp only <;> omega)
  rw [List.length_range'] at h
  change (compactCounted labels c).2 ≤ _ at h
  omega

/-- Filter and map, charging one visit per input and one cons per emitted edge. -/
private def filterMapCounted {α β : Type*} (f : α → Option β) : List α → List β × Nat
  | [] => ([], 0)
  | e :: es =>
    let tail := filterMapCounted f es
    match f e with
    | none => (tail.1, 1 + tail.2)
    | some out => (out :: tail.1, 2 + tail.2)

private theorem filterMapCounted_ret {α β : Type*} (f : α → Option β) (xs : List α) :
    (filterMapCounted f xs).1 = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [filterMapCounted, List.filterMap_cons, h, ih]

private theorem filterMapCounted_work_le {α β : Type*} (f : α → Option β) (xs : List α) :
    (filterMapCounted f xs).2 ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [filterMapCounted]
  | cons x xs ih =>
    rw [filterMapCounted, List.length_cons]
    split <;> dsimp only <;> omega

private def keepComponentCounted {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    (labels : Array Nat) : SearchState α × Nat :=
  let ((n, remap), spent) := compactCounted labels (labels.getD g.source 0)
  let (edges, scans) := filterMapCounted (fun e ↦
    match remap.getD e.left none, remap.getD e.right none with
    | some u, some v => some (IndexedEdge.mk u v e.key)
    | _, _ => none) low
  (⟨n, edges, (remap.getD g.source none).getD n, (remap.getD g.target none).getD n⟩,
    spent + scans)

private theorem keepComponentCounted_ret {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α)) (labels : Array Nat) :
    (keepComponentCounted g low labels).1 = keepComponent g low labels := by
  unfold keepComponentCounted keepComponent
  dsimp only
  generalize h : compactCounted labels (labels.getD g.source 0) = q
  have he := compactCounted_ret labels (labels.getD g.source 0)
  rw [h] at he
  rcases q with ⟨⟨n, remap⟩, spent⟩
  rw [← he]
  change SearchState.mk n ((filterMapCounted _ low).1) _ _ = _
  rw [filterMapCounted_ret]
  rfl

private theorem keepComponentCounted_work_le {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α)) (labels : Array Nat) :
    (keepComponentCounted g low labels).2 ≤ 3 * labels.size + 2 * low.length := by
  unfold keepComponentCounted
  generalize h : compactCounted labels (labels.getD g.source 0) = q
  have hc := compactCounted_work_le labels (labels.getD g.source 0)
  rw [h] at hc
  rcases q with ⟨⟨n, remap⟩, spent⟩
  dsimp only at hc ⊢
  exact Nat.add_le_add hc (filterMapCounted_work_le _ _)

private def contractComponentsCounted {α : Type*} (g : SearchState α) (high : List (IndexedEdge α))
    (f : Forest) : SearchState α × Nat :=
  let component := fun u ↦ f.label.getD u 0 - 1
  let (edges, spent) := filterMapCounted (fun e ↦
    let u := component e.left
    let v := component e.right
    if u == v then none else some (IndexedEdge.mk u v e.key)) high
  (⟨f.count, edges, component g.source, component g.target⟩, spent)

private theorem contractComponentsCounted_ret {α : Type*} (g : SearchState α)
    (high : List (IndexedEdge α)) (f : Forest) :
    (contractComponentsCounted g high f).1 = contractComponents g high f := by
  unfold contractComponentsCounted contractComponents
  dsimp only
  rw [filterMapCounted_ret]

private theorem contractComponentsCounted_work_le {α : Type*} (g : SearchState α)
    (high : List (IndexedEdge α)) (f : Forest) :
    (contractComponentsCounted g high f).2 ≤ 2 * high.length :=
  filterMapCounted_work_le _ _

private def reduceRoundCounted {α : Type*} (g : SearchState α) (low high : List (IndexedEdge α)) :
    TimeM Nat (SearchState α) :=
  let (adj, build) := adjacencyCounted g.vertexCount low
  let (f, traverse) := forestCounted adj
  let (child, rename) := if f.label.getD g.source 0 == f.label.getD g.target 0 then
    keepComponentCounted g low f.label else contractComponentsCounted g high f
  ⟨child, build + traverse + 1 + rename⟩

private theorem reduceRoundCounted_ret {α : Type*} (g : SearchState α)
    (low high : List (IndexedEdge α)) :
    (reduceRoundCounted g low high).ret = reduceRound g low high := by
  unfold reduceRoundCounted reduceRound
  dsimp only
  rw [adjacencyCounted_ret, forestCounted_ret]
  split
  · exact keepComponentCounted_ret ..
  · exact contractComponentsCounted_ret ..

private theorem reduceRoundCounted_work_le {α : Type*} (g : SearchState α)
    (low high : List (IndexedEdge α))
    (h : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    (reduceRoundCounted g low high).time ≤
      6 * g.vertexCount + 6 * low.length + 2 * high.length + 1 := by
  have hb := adjacencyCounted_work_le g.vertexCount low
  have hf := forestCounted_edge_work_le g.vertexCount low h
  have hs := (forest_adjacency_labels h).1
  unfold reduceRoundCounted
  dsimp only
  change (adjacencyCounted g.vertexCount low).2 +
      (forestCounted (adjacencyCounted g.vertexCount low).1).2 + 1 +
      (if _ then keepComponentCounted g low _ else contractComponentsCounted g high _).2 ≤ _
  rw [adjacencyCounted_ret, forestCounted_ret]
  split
  · have hk := keepComponentCounted_work_le g low (forest (adjacency g.vertexCount low)).label
    rw [hs] at hk
    omega
  · have hk := contractComponentsCounted_work_le g high (forest (adjacency g.vertexCount low))
    omega

private def trimConnectedCounted {α : Type*} (g : SearchState α) :
    TimeM Nat (Option (SearchState α)) :=
  let (adj, build) := adjacencyCounted g.vertexCount g.edges
  let (f, traverse) := forestCounted adj
  if f.label.getD g.source 0 == f.label.getD g.target 0 then
    let (child, rename) := keepComponentCounted g g.edges f.label
    ⟨some child, build + traverse + 1 + rename⟩
  else ⟨none, build + traverse + 1⟩

private theorem trimConnectedCounted_ret {α : Type*} (g : SearchState α) :
    (trimConnectedCounted g).ret = trimConnected g := by
  unfold trimConnectedCounted trimConnected
  dsimp only
  rw [adjacencyCounted_ret, forestCounted_ret]
  split <;> simp only [keepComponentCounted_ret]

private theorem trimConnectedCounted_work_le {α : Type*} (g : SearchState α)
    (h : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    (trimConnectedCounted g).time ≤ 6 * g.vertexCount + 6 * g.edges.length + 1 := by
  have hb := adjacencyCounted_work_le g.vertexCount g.edges
  have hf := forestCounted_edge_work_le g.vertexCount g.edges h
  have hs := (forest_adjacency_labels h).1
  unfold trimConnectedCounted
  dsimp only
  rw [adjacencyCounted_ret, forestCounted_ret]
  split
  · have hk := keepComponentCounted_work_le g g.edges
      (forest (adjacency g.vertexCount g.edges)).label
    rw [hs] at hk
    dsimp only
    omega
  · dsimp only
    omega

private theorem compact_count_le_size (labels : Array Nat) (c : Nat) :
    (compact labels c).1 ≤ labels.size := by
  rw [compact_eq_foldl]
  have bound : ∀ (xs : List Nat) (st : Nat × Array (Option Nat)),
      (xs.foldl (compactStep labels c) st).1 ≤ st.1 + xs.length := by
    intro xs st
    induction xs generalizing st with
    | nil => simp
    | cons u us ih =>
      rw [List.foldl_cons, List.length_cons]
      have step : (compactStep labels c st u).1 ≤ st.1 + 1 := by
        unfold compactStep
        split <;> dsimp only <;> omega
      have h := ih (compactStep labels c st u)
      omega
  simpa only [List.length_range', Nat.zero_add] using bound (List.range' 0 labels.size)
    (0, Array.replicate labels.size none)

private theorem reduceRound_vertices_le {α : Type*} (g : SearchState α)
    (low high : List (IndexedEdge α))
    (hin : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    (reduceRound g low high).vertexCount ≤ g.vertexCount := by
  have h := forest_adjacency_labels hin
  unfold reduceRound
  dsimp only
  split
  · change (compact (forest (adjacency g.vertexCount low)).label _).1 ≤ _
    exact (compact_count_le_size _ _).trans h.1.le
  · exact h.2.2.2.1

private theorem reduceRound_edges_le {α : Type*} (g : SearchState α)
    (low high : List (IndexedEdge α)) :
    (reduceRound g low high).edges.length ≤ max low.length high.length := by
  unfold reduceRound
  dsimp only
  split
  · have h := (keepComponent_keys_sublist g low
      (forest (adjacency g.vertexCount low)).label).length_le
    exact (by simpa only [List.length_map] using h : _ ≤ low.length).trans (le_max_left _ _)
  · have h := (contractComponents_keys_sublist g high
      (forest (adjacency g.vertexCount low))).length_le
    exact (by simpa only [List.length_map] using h : _ ≤ high.length).trans (le_max_right _ _)

-- The map to keys, the rank length, and the two lengths in the shrink guard inspect at most
-- four copies of the round’s edge count: the reducer and trim only remove edges.
private def selectEdgeKey {α : Type*} [LinearOrder α] (keys : List α) : TimeM Nat (Option α) :=
  let selection := TimeM.medianOfMediansEvents keys ((keys.length - 1) / 2)
  ⟨selection.ret, selection.time + 4 * keys.length⟩

/-- The trimmed search, charging selection events and the executed graph loops. -/
private def searchMeasured {α : Type*} [LinearOrder α] : Nat → SearchState α → TimeM Nat (Option α)
  | 0, _ => pure none
  | fuel + 1, g =>
    match g.edges with
    | [] => pure none
    | [e] => pure (
      if (e.left == g.source && e.right == g.target) ||
          (e.right == g.source && e.left == g.target) then some e.key else none)
    | e₁ :: e₂ :: rest => do
      let keys := (e₁ :: e₂ :: rest).map IndexedEdge.key
      let median ← selectEdgeKey keys
      match median with
      | none => return none
      | some pivot =>
        let low ← filterComparisons (fun e ↦ decide (e.key ≤ pivot)) g.edges
        let high ← filterComparisons (fun e ↦ decide (pivot < e.key)) g.edges
        let raw ← reduceRoundCounted g low high
        match ← trimConnectedCounted raw with
        | none => return none
        | some child =>
          if 3 * child.edges.length ≤ 2 * g.edges.length then searchMeasured fuel child
          else pure none

private theorem searchMeasured_ret {α : Type*} [LinearOrder α] (fuel : Nat) (g : SearchState α) :
    (searchMeasured fuel g).ret = (searchTrimmed fuel g).ret := by
  induction fuel generalizing g with
  | zero => rfl
  | succ fuel ih =>
    cases he : g.edges with
    | nil => simp [searchMeasured, searchTrimmed, he]
    | cons e rest =>
      cases rest with
      | nil => simp [searchMeasured, searchTrimmed, he]
      | cons e₂ rest =>
        simp only [searchMeasured, searchTrimmed, he, TimeM.ret_bind, selectEdgeKey,
          TimeM.medianOfMediansEvents_ret]
        split
        · rfl
        · simp only [TimeM.ret_bind, reduceRoundCounted_ret, trimConnectedCounted_ret]
          split
          · rfl
          · split
            · exact ih _
            · rfl

set_option maxHeartbeats 1000000 in
-- Elaborating the joint bound for reduction and trimming exceeds the default heartbeat limit.
private theorem searchMeasured_work_le {α : Type*} [LinearOrder α] (fuel : Nat) (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) (hne : g.source ≠ g.target) :
    (searchMeasured fuel g).time ≤ 12 * g.vertexCount + 13800 * g.edges.length := by
  induction fuel generalizing g with
  | zero => simp [searchMeasured]
  | succ fuel ih =>
    cases he : g.edges with
    | nil => simp [searchMeasured, he]
    | cons e rest =>
      cases rest with
      | nil => simp [searchMeasured, he]
      | cons e₂ rest =>
        have hm : 2 ≤ g.edges.length := by rw [he]; simp
        simp only [searchMeasured, he, TimeM.time_bind, selectEdgeKey, filterComparisons,
          List.length_map]
        rw [← he]
        have hmedian := TimeM.medianOfMediansEvents_time (g.edges.map IndexedEdge.key)
          ((g.edges.length - 1) / 2)
        simp only [List.length_map] at hmedian
        split
        · simp only [TimeM.time_pure]
          omega
        · rename_i p _
          simp only [TimeM.time_bind, reduceRoundCounted_ret, trimConnectedCounted_ret]
          let low := g.edges.filter (fun e ↦ decide (e.key ≤ p))
          let high := g.edges.filter (fun e ↦ decide (p < e.key))
          let raw := reduceRound g low high
          have hlow : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount :=
            fun e h ↦ hin e (List.mem_filter.mp h).1
          have hl : low.length ≤ g.edges.length := List.length_filter_le _ _
          have hh : high.length ≤ g.edges.length := List.length_filter_le _ _
          obtain ⟨⟨hrs, hrt, hre, hrne⟩, _⟩ := reduceRound_reachable_iff g p hin hs ht
          have hraw_n : raw.vertexCount ≤ g.vertexCount := reduceRound_vertices_le _ _ _ hlow
          have hraw_m : raw.edges.length ≤ g.edges.length :=
            (reduceRound_edges_le _ _ _).trans (max_le hl hh)
          have hreduce := reduceRoundCounted_work_le g low high hlow
          have htrimWork := trimConnectedCounted_work_le raw hre
          split
          · simp only [TimeM.time_pure]
            change _ + (g.edges.length + (g.edges.length +
              ((reduceRoundCounted g low high).time + ((trimConnectedCounted raw).time + 0)))) ≤ _
            omega
          · rename_i child htrim
            split
            · rename_i hshrink
              obtain ⟨⟨hcs, hct, hce, hcne⟩, _⟩ :=
                trimConnected_spec raw hre hrs (hrne hne) htrim
              have hnchild := trimConnected_vertices_le raw hre hrs (hrne hne) htrim
              have hr := ih child hce hcs hct hcne
              change _ + (g.edges.length + (g.edges.length +
                ((reduceRoundCounted g low high).time + ((trimConnectedCounted raw).time +
                  (searchMeasured fuel child).time)))) ≤ _
              omega
            · simp only [TimeM.time_pure]
              change _ + (g.edges.length + (g.edges.length +
                ((reduceRoundCounted g low high).time + ((trimConnectedCounted raw).time + 0)))) ≤ _
              omega

private def recoverCounted (parents : Array Nat) (source : Nat) :
    Nat → Nat → List Nat → Option (List Nat) × Nat
  | 0, _, _ => (none, 0)
  | fuel + 1, v, path =>
    if v == source then (some (v :: path), 1)
    else
      let u := parents.getD v parents.size
      if u < parents.size then
        let rest := recoverCounted parents source fuel u (v :: path)
        (rest.1, rest.2 + 1)
      else (none, 1)

private theorem recoverCounted_spec (parents : Array Nat) (source fuel v : Nat)
    (xs : List Nat) : (recoverCounted parents source fuel v xs).1 =
      recover parents source fuel v xs ∧ (recoverCounted parents source fuel v xs).2 ≤ fuel := by
  induction fuel generalizing v xs with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ fuel ih =>
    simp only [recoverCounted, recover]
    split
    · exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    · split
      · exact ⟨(ih _ _).1, Nat.succ_le_succ (ih _ _).2⟩
      · exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩

private def pathAtCutoffMeasured {α : Type*} (g : SearchState α) (low : List (IndexedEdge α)) :
    TimeM Nat (Option (List Nat)) :=
  let n := g.vertexCount
  let (adj, build) := adjacencyCounted n low
  let f : Forest := ⟨(Array.replicate n 0).set! g.source 1, Array.replicate n n, 1⟩
  let (f, exploreCost) := exploreCounted adj 1 n [g.source] f
  let (path, follow) := recoverCounted f.parent g.source n g.target []
  ⟨path, build + (2 * n + 1) + exploreCost + follow⟩

private theorem pathAtCutoffMeasured_ret {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α)) :
    (pathAtCutoffMeasured g low).ret = pathAtCutoff g low := by
  unfold pathAtCutoffMeasured pathAtCutoff
  dsimp only
  rw [adjacencyCounted_ret, (recoverCounted_spec ..).1, exploreCounted_ret]

private theorem pathAtCutoffMeasured_work_le {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α))
    (hin : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) :
    (pathAtCutoffMeasured g low).time ≤ 5 * g.vertexCount + 4 * low.length + 1 := by
  let n := g.vertexCount
  let adj := adjacency n low
  let l := Array.replicate n 0
  let f : Forest := ⟨l.set! g.source 1, Array.replicate n n, 1⟩
  let explored := exploreCounted adj 1 n [g.source] f
  have adjSize : adj.size = n := adjacency_size _ _
  have lSize : l.size = n := Array.size_replicate ..
  have hr : ∀ u v, v ∈ adj.getD u [] → v < adj.size := by
    intro u v h
    obtain ⟨e, he, hi⟩ := incident_of_mem_adjacency low h
    exact adjSize.symm ▸ incident_right_lt (hin e he) hi
  have hzero : l.getD g.source 0 = 0 := by
    change (Array.replicate n 0).getD g.source 0 = 0
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have hexplore := exploreCounted_source_charge adj (by omega : (1 : Nat) ≠ 0) hr n
    (Array.replicate n n) 1 (lSize.trans adjSize.symm) (adjSize.symm ▸ hs) hzero
  change explored.2 + unlabeledCharge adj explored.1.label ≤ unlabeledCharge adj l at hexplore
  have all : unlabeledCharge adj l = n + 2 * low.length := by
    have ha := adjacency_entries n low hin
    change (Finset.range adj.size).sum (fun u ↦ (adj.getD u []).length) = _ at ha
    rw [adjSize] at ha
    rw [unlabeledCharge_replicate, sum_scanCharge, ha]
  have hbuild := adjacencyCounted_work_le n low
  have hfollow := (recoverCounted_spec explored.1.parent g.source n g.target []).2
  unfold pathAtCutoffMeasured
  dsimp only
  rw [adjacencyCounted_ret]
  change (adjacencyCounted n low).2 + (2 * n + 1) + explored.2 +
    (recoverCounted explored.1.parent g.source n g.target []).2 ≤ _
  omega

private theorem searchMeasured_ret_eq_search {α : Type*} [LinearOrder α]
    (fuel : Nat) (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) (hne : g.source ≠ g.target)
    (hd : (g.edges.map IndexedEdge.key).Nodup) (hf : g.edges.length < fuel) :
    (searchMeasured fuel g).ret = (search fuel g).ret := by
  rw [searchMeasured_ret]
  cases ha : (searchTrimmed fuel g).ret with
  | none =>
    cases hb : (search fuel g).ret with
    | none => rfl
    | some b =>
      have reach := (search_sound fuel g hin hs ht hne b hb).1
      obtain ⟨a, h⟩ := searchTrimmed_complete fuel g hin hs ht hne hd hf b reach
      rw [ha] at h
      cases h
  | some a =>
    obtain ⟨hreach, hmin⟩ := searchTrimmed_sound fuel g hin hs ht hne a ha
    obtain ⟨b, hb⟩ := search_complete fuel g hin hs ht hne hd hf a hreach
    have hb' := search_sound fuel g hin hs ht hne b hb
    rw [hb, le_antisymm (hmin b hb'.1) (hb'.2 a hreach)]

private def anyCounted {α : Type*} (p : α → Bool) : List α → TimeM Nat Bool
  | [] => pure false
  | a :: as =>
    if p a then ⟨true, 1⟩
    else
      let r := anyCounted p as
      ⟨r.ret, 1 + r.time⟩

private theorem anyCounted_spec {α : Type*} (p : α → Bool) (xs : List α) :
    (anyCounted p xs).ret = xs.any p ∧ (anyCounted p xs).time ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons a as ih =>
    cases hp : p a
    · simp only [anyCounted, hp, Bool.false_eq_true, ite_false, List.any_cons, Bool.false_or,
        List.length_cons]
      exact ⟨ih.1, by have h := ih.2; omega⟩
    · simp only [anyCounted, hp, ite_true, List.any_cons, Bool.true_or, List.length_cons]
      exact ⟨True.intro, Nat.succ_le_succ (Nat.zero_le _)⟩

private def invalidEndpoint {α : Type*} (g : SearchState α) (e : IndexedEdge α) : Bool :=
  decide (g.vertexCount ≤ e.left) || decide (g.vertexCount ≤ e.right)

private theorem validEndpoints_false {α : Type*} (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    g.edges.any (invalidEndpoint g) = false := by
  cases hz : g.edges.any (invalidEndpoint g)
  · rfl
  · obtain ⟨e, he, hc⟩ := List.any_eq_true.mp hz
    have hp := hin e he
    simp [invalidEndpoint, not_le_of_gt hp.1, not_le_of_gt hp.2] at hc

private def bottleneckPathMeasured {α : Type*} [LinearOrder α] (g : SearchState α) :
    TimeM Nat (Option (α × List Nat)) :=
  if g.source == g.target || g.source ≥ g.vertexCount || g.target ≥ g.vertexCount then pure none
  else
    let bad := anyCounted (invalidEndpoint g) g.edges
    if bad.ret then ⟨none, bad.time⟩
    else
      let m := g.edges.length
      let cutoff := searchMeasured (m + 1) g
      match cutoff.ret with
      | none => ⟨none, bad.time + m + cutoff.time⟩
      | some x =>
        let low := filterComparisons (fun e ↦ decide (e.key ≤ x)) g.edges
        let path := pathAtCutoffMeasured g low.ret
        ⟨path.ret.map (fun p ↦ (x, p)), bad.time + m + cutoff.time + low.time + path.time⟩

private theorem bottleneckPathMeasured_ret {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) (hne : g.source ≠ g.target)
    (hd : (g.edges.map IndexedEdge.key).Nodup) :
    (bottleneckPathMeasured g).ret = (bottleneckPathCounted g).ret := by
  have ha := validEndpoints_false g hin
  have hb := (anyCounted_spec (invalidEndpoint g) g.edges).1.trans ha
  have hguard : (g.source == g.target || g.source ≥ g.vertexCount || g.target ≥ g.vertexCount) =
      false := by simp [hne, not_le_of_gt hs, not_le_of_gt ht]
  have hold : (g.source == g.target || g.source ≥ g.vertexCount || g.target ≥ g.vertexCount ||
      g.edges.any (fun e ↦ e.left ≥ g.vertexCount || e.right ≥ g.vertexCount)) = false := by
    change ((g.source == g.target || g.source ≥ g.vertexCount || g.target ≥ g.vertexCount) ||
      g.edges.any (invalidEndpoint g)) = false
    simp only [hguard, ha, Bool.false_or]
  simp only [bottleneckPathCounted, hold, Bool.false_eq_true, ite_false, TimeM.ret_bind]
  simp only [bottleneckPathMeasured, hguard, hb, Bool.false_eq_true, ite_false]
  rw [searchMeasured_ret_eq_search _ g hin hs ht hne hd (Nat.lt_succ_self _)]
  generalize (search (g.edges.length + 1) g).ret = ans
  cases ans with
  | none => rfl
  | some x =>
    simp only [TimeM.ret_bind, pathAtCutoffMeasured_ret, TimeM.ret_pure]
    cases pathAtCutoff g (filterComparisons (fun e ↦ decide (e.key ≤ x)) g.edges).ret <;> rfl

/-- The measured search and final recovery together use a linear number of the charged events. -/
private theorem bottleneckPathMeasured_work_le {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) (hne : g.source ≠ g.target) :
    (bottleneckPathMeasured g).time ≤ 17 * g.vertexCount + 13807 * g.edges.length + 1 := by
  have ha := validEndpoints_false g hin
  have sp := anyCounted_spec (invalidEndpoint g) g.edges
  have hb := sp.1.trans ha
  have hguard : (g.source == g.target || g.source ≥ g.vertexCount || g.target ≥ g.vertexCount) =
      false := by simp [hne, not_le_of_gt hs, not_le_of_gt ht]
  have work := searchMeasured_work_le (g.edges.length + 1) g hin hs ht hne
  unfold bottleneckPathMeasured
  simp only [hguard, Bool.false_eq_true, ite_false, hb]
  split
  · have hc := sp.2
    dsimp only
    omega
  · rename_i x _
    let low := g.edges.filter (fun e ↦ decide (e.key ≤ x))
    have hl : low.length ≤ g.edges.length := List.length_filter_le _ _
    have hlow : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount :=
      fun e h ↦ hin e (List.mem_filter.mp h).1
    have hpath := pathAtCutoffMeasured_work_le g low hlow hs
    have hc := sp.2
    change (anyCounted (invalidEndpoint g) g.edges).time + g.edges.length +
      (searchMeasured (g.edges.length + 1) g).time + g.edges.length +
      (pathAtCutoffMeasured g low).time ≤ _
    omega

/-- Give each occurrence its original position and charge one construction per edge. -/
private def indexedEdgesMeasured {α : Type*} (i : Nat) :
    List (IndexedEdge α) → List (IndexedEdge (α ×ₗ Nat)) × Nat
  | [] => ([], 0)
  | e :: es =>
    let tail := indexedEdgesMeasured (i + 1) es
    (⟨e.left, e.right, toLex (e.key, i)⟩ :: tail.1, tail.2 + 1)

private theorem indexedEdgesMeasured_spec {α : Type*} (i : Nat) (xs : List (IndexedEdge α)) :
    (indexedEdgesMeasured i xs).1 = indexedEdges xs i ∧
      (indexedEdgesMeasured i xs).2 = xs.length := by
  induction xs generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    simp only [indexedEdgesMeasured, indexedEdges, List.zipIdx_cons, List.map_cons,
      List.length_cons, List.cons.injEq, true_and]
    have h := ih (i + 1)
    exact ⟨h.1, congrArg Nat.succ h.2⟩

private theorem indexedEdges_valid {α : Type*} {g : SearchState α}
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) :
    ∀ e ∈ indexedEdges g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount := by
  intro e he
  obtain ⟨orig, horig, _, hl, hr, _⟩ := mem_indexedEdges he
  rw [hl, hr]
  exact hin orig horig

/-- Deterministic selection by lower-median deletion and contraction. On in-range inputs,
return an optimal source-to-target path and its bottleneck, or no path if disconnected.
For a coincident pair the path is a singleton with bottleneck `⊥`. The cost counts the
selector's structural events (including lexicographic key comparisons), edge-list passes,
adjacency and remapping slot initializations, adjacency operations, worklist steps and path
recovery. It charges the label and parent slots for the final path traversal, but not their
initialization in the component forests of the recursive rounds. It does not measure elapsed
time or heap allocations. -/
def bottleneckPathLinear {α : Type*} [LinearOrder α] (g : SearchState α) :
    TimeM Nat (Option (WithBot α × List Nat)) :=
  if g.source = g.target then
    if g.source < g.vertexCount then ⟨some (⊥, [g.source]), 1⟩ else pure none
  else
    let (edges, indexCost) := indexedEdgesMeasured 0 g.edges
    let r := bottleneckPathMeasured ⟨g.vertexCount, edges, g.source, g.target⟩
    ⟨r.ret.map (fun (key, path) ↦ (((ofLex key).1 : WithBot α), path)), indexCost + r.time⟩

/- The measured and reference routines return the same result on well-formed inputs. -/
theorem bottleneckPathLinear_ret {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) :
    (bottleneckPathLinear g).ret = bottleneckPathRefined g := by
  by_cases h : g.source = g.target
  · simp only [bottleneckPathLinear, bottleneckPathRefined, ite_eq_left h, ite_eq_left hs]
  · rw [bottleneckPathRefined_eq g h]
    simp only [bottleneckPathLinear, ite_eq_right h]
    rw [(indexedEdgesMeasured_spec 0 g.edges).1]
    rw [bottleneckPathMeasured_ret ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩
      (indexedEdges_valid hin) hs ht h (indexedEdges_keys_nodup g.edges 0)]
    rfl

/-- If the endpoints and all listed edges are in range, the search charges at most
`17 * n + 13808 * m + 1` events for `n` vertices and `m` input edges, including the initial
indexing and the final path traversal. The event model is that of `bottleneckPathLinear`. -/
theorem bottleneckPathLinear_work_le {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) :
    (bottleneckPathLinear g).time ≤ 17 * g.vertexCount + 13808 * g.edges.length + 1 := by
  unfold bottleneckPathLinear
  split
  · change 1 ≤ 17 * g.vertexCount + 13808 * g.edges.length + 1
    omega
  · rename_i h
    change (indexedEdgesMeasured 0 g.edges).2 + (bottleneckPathMeasured
      ⟨g.vertexCount, (indexedEdgesMeasured 0 g.edges).1, g.source, g.target⟩).time ≤ _
    rw [(indexedEdgesMeasured_spec 0 g.edges).1, (indexedEdgesMeasured_spec 0 g.edges).2]
    have hp := bottleneckPathMeasured_work_le
      ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ (indexedEdges_valid hin) hs ht h
    have hm : (indexedEdges g.edges).length = g.edges.length := by simp [indexedEdges]
    dsimp only at hp
    rw [hm] at hp
    omega

end Cslib.Algorithms.Lean.BottleneckSearch
