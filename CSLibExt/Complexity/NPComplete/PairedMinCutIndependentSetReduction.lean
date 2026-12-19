/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PairedMinCut
public import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-!
# An Independent Set instance map to paired minimum cut

This module constructs and proves correctness of an instance map from the repository's canonical
Independent Set language to minimum multiple s-t cut. It preserves acceptance on every bit string,
including malformed encodings and impossible cardinality bounds. The target is a simple weighted
graph. This is a correctness result, not a polynomial-time implementation theorem.

The construction is derived here. For each original graph edge, a fresh copy of an anchor is
forced to agree with the anchor by an edge whose weight exceeds the cost bound. Three additional
edges contribute a fixed baseline plus a penalty when both endpoints lie in the selected set.
Edges from the original vertices to the opposite anchor side reward selection. A sufficiently
large conflict penalty therefore forces the selected vertices to form an independent set.
-/

open CSLibExt.Complexity.NPComplete.PairedMinCut
open Cslib.Complexity.Karp (adjBits pairs)

namespace CSLibExt.Complexity.NPComplete.PairedMinCut

private def chosen (c : ℕ → Bool) (anchor v : ℕ) : Bool := c v != c anchor

private def liftedEdges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  (pairs n).filter fun e => adjBits n bits e.1 e.2

private def ensureAnchor (anchor copy penalty : ℕ) : WeightedEdge :=
  (((anchor, true), (copy, true)), penalty)

private def edgeTerms (copy u v weight : ℕ) : List WeightedEdge :=
  [(((u, true), (v, false)), weight), (((u, true), (copy, true)), weight),
    (((v, true), (copy, true)), weight)]

private def reward (anchor v : ℕ) : WeightedEdge := (((v, true), (anchor, false)), 1)

private def instanceOf (k n : ℕ) (bits : List Bool) : Instance :=
  let found := liftedEdges n bits
  let weight := n + 1
  let bound := weight * found.length + (n - k)
  let terms := found.zipIdx.flatMap fun ((u, v), j) =>
    let copy := n + 1 + j
    ensureAnchor n copy (bound + 1) :: edgeTerms copy u v weight
  (n + 1 + found.length, (List.range n).map (reward n) ++ terms, bound)

private theorem anchor_cost (c : ℕ → Bool) (anchor copy penalty : ℕ) :
    cutWeight c [ensureAnchor anchor copy penalty] =
      if c anchor = c copy then 0 else penalty := by
  cases h : c anchor <;> cases h' : c copy <;>
    simp [cutWeight, ensureAnchor, crosses, selected, h, h']

private theorem edgeTerms_cost (c : ℕ → Bool) (copy u v weight : ℕ) :
    cutWeight c (edgeTerms copy u v weight) = weight +
      (if chosen c copy u && chosen c copy v then 2 * weight else 0) := by
  cases h : c copy <;> cases hu : c u <;> cases hv : c v <;>
    simp [cutWeight, edgeTerms, crosses, selected, chosen, h, hu, hv] <;> omega

private theorem reward_cost (c : ℕ → Bool) (anchor v : ℕ) :
    cutWeight c [reward anchor v] = if chosen c anchor v then 0 else 1 := by
  cases h : c anchor <;> cases hv : c v <;>
    simp [cutWeight, reward, crosses, selected, chosen, h, hv]

private theorem cutWeight_append (c : ℕ → Bool) (left right : List WeightedEdge) :
    cutWeight c (left ++ right) = cutWeight c left + cutWeight c right := by
  simp [cutWeight]

private theorem cutWeight_cons (c : ℕ → Bool) (e : WeightedEdge) (es : List WeightedEdge) :
    cutWeight c (e :: es) = cutWeight c [e] + cutWeight c es := by
  exact cutWeight_append c [e] es

private theorem cost_le_of_mem (c : ℕ → Bool) {e : WeightedEdge} {es : List WeightedEdge}
    (he : e ∈ es) : cutWeight c [e] ≤ cutWeight c es := by
  induction es with
  | nil => simp at he
  | cons e' es ih =>
    rw [cutWeight_cons]
    rcases List.mem_cons.mp he with rfl | hm
    · exact Nat.le_add_right _ _
    · exact (ih hm).trans (Nat.le_add_left _ _)

private theorem eq_anchor_of_cut_cost (c : ℕ → Bool) (anchor copy bound : ℕ)
    {es : List WeightedEdge} (he : ensureAnchor anchor copy (bound + 1) ∈ es)
    (hcost : cutWeight c es ≤ bound) : c anchor = c copy := by
  have hb := (cost_le_of_mem c he).trans hcost
  by_contra h
  rw [anchor_cost, ite_eq_right h] at hb
  omega

private def edgeBlock (anchor weight bound : ℕ) (indexedEdge : (ℕ × ℕ) × ℕ) :
    List WeightedEdge :=
  let (e, j) := indexedEdge
  let copy := anchor + 1 + j
  ensureAnchor anchor copy (bound + 1) :: edgeTerms copy e.1 e.2 weight

private def conflict (c : ℕ → Bool) (anchor : ℕ) (e : (ℕ × ℕ) × ℕ) : Bool :=
  chosen c anchor e.1.1 && chosen c anchor e.1.2

private theorem edgeBlock_cost (c : ℕ → Bool) (anchor weight bound : ℕ)
    (e : (ℕ × ℕ) × ℕ) (hc : c (anchor + 1 + e.2) = c anchor) :
    cutWeight c (edgeBlock anchor weight bound e) =
      weight + (if conflict c anchor e then 2 * weight else 0) := by
  obtain ⟨⟨u, v⟩, i⟩ := e
  unfold edgeBlock
  rw [cutWeight_cons, anchor_cost, edgeTerms_cost]
  simp [hc, conflict, chosen]

private theorem edgeBlocks_cost (c : ℕ → Bool) (anchor weight bound : ℕ)
    (indexed : List ((ℕ × ℕ) × ℕ))
    (hc : ∀ e ∈ indexed, c (anchor + 1 + e.2) = c anchor) :
    cutWeight c (indexed.flatMap (edgeBlock anchor weight bound)) =
      (indexed.length + 2 * (indexed.countP (conflict c anchor))) * weight := by
  induction indexed with
  | nil => simp [cutWeight]
  | cons e es ih =>
    rw [List.flatMap_cons, cutWeight_append, edgeBlock_cost c anchor weight bound e
      (hc e (List.mem_cons_self ..)), ih (fun d hd => hc d (List.mem_cons_of_mem e hd))]
    cases he : conflict c anchor e <;>
      simp [he, Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm]

private def gadget (k n : ℕ) (edges : List (ℕ × ℕ)) : Instance :=
  let weight := n + 1
  let bound := weight * edges.length + (n - k)
  (n + 1 + edges.length,
    (List.range n).map (reward n) ++ edges.zipIdx.flatMap (edgeBlock n weight bound), bound)

private theorem gadget_eq_instance (k n : ℕ) (bits : List Bool) :
    gadget k n (liftedEdges n bits) = instanceOf k n bits := rfl

private theorem rewardList_cost (c : ℕ → Bool) (anchor : ℕ) (vertices : List ℕ) :
    cutWeight c (vertices.map (reward anchor)) = vertices.length -
      vertices.countP (chosen c anchor) := by
  induction vertices with
  | nil => simp [cutWeight]
  | cons v vs ih =>
    change cutWeight c (reward anchor v :: vs.map (reward anchor)) = _
    rw [cutWeight_cons, reward_cost, ih]
    have hb := List.countP_le_length (p := chosen c anchor) (l := vs)
    cases h : chosen c anchor v <;> simp [h]; omega

private theorem copy_agrees_of_feasible (k n : ℕ) (edges : List (ℕ × ℕ))
    (c : Fin (gadget k n edges).1 → Bool)
    (hcost : cutWeight (extendChoice c) (gadget k n edges).2.1 ≤ (gadget k n edges).2.2) :
    ∀ e ∈ edges.zipIdx, extendChoice c (n + 1 + e.2) = extendChoice c n := by
  intro e he
  have hm : ensureAnchor n (n + 1 + e.2) ((n + 1) * edges.length + (n - k) + 1) ∈
      (gadget k n edges).2.1 := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self ..⟩
  exact (eq_anchor_of_cut_cost (extendChoice c) n (n + 1 + e.2) _ hm hcost).symm

private theorem gadget_cost_identity (k n : ℕ) (edges : List (ℕ × ℕ)) (c : ℕ → Bool)
    (hc : ∀ e ∈ edges.zipIdx, c (n + 1 + e.2) = c n) :
    cutWeight c (gadget k n edges).2.1 =
      n - (List.range n).countP (chosen c n) +
      (edges.length + 2 * edges.zipIdx.countP (conflict c n)) * (n + 1) := by
  rw [show (gadget k n edges).2.1 = (List.range n).map (reward n) ++
      edges.zipIdx.flatMap (edgeBlock n (n + 1) ((n + 1) * edges.length + (n - k))) from rfl,
    cutWeight_append, rewardList_cost, edgeBlocks_cost c n _ _ _ hc]
  simp

private theorem no_conflict_of_feasible (k n : ℕ) (edges : List (ℕ × ℕ)) (hk : k ≤ n)
    (c : Fin (gadget k n edges).1 → Bool)
    (hcost : cutWeight (extendChoice c) (gadget k n edges).2.1 ≤ (gadget k n edges).2.2) :
    edges.zipIdx.countP (conflict (extendChoice c) n) = 0 ∧
      k ≤ (List.range n).countP (chosen (extendChoice c) n) := by
  have hc := copy_agrees_of_feasible k n edges c hcost
  rw [gadget_cost_identity k n edges _ hc] at hcost
  change n - (List.range n).countP (chosen (extendChoice c) n) +
    (edges.length + 2 * edges.zipIdx.countP (conflict (extendChoice c) n)) * (n + 1) ≤
    (n + 1) * edges.length + (n - k) at hcost
  rw [Nat.add_mul, Nat.mul_comm (n + 1) edges.length] at hcost
  have hb := List.countP_le_length (p := chosen (extendChoice c) n) (l := List.range n)
  simp only [List.length_range] at hb
  constructor
  · by_contra h
    have positive : 1 ≤ edges.zipIdx.countP (conflict (extendChoice c) n) := by omega
    have lower := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 2 positive)
    omega
  · omega

private theorem no_conflict_on_edges (k n : ℕ) (edges : List (ℕ × ℕ)) (hk : k ≤ n)
    (c : Fin (gadget k n edges).1 → Bool)
    (hcost : cutWeight (extendChoice c) (gadget k n edges).2.1 ≤ (gadget k n edges).2.2) :
    ∀ e ∈ edges, ¬ (chosen (extendChoice c) n e.1 = true ∧
      chosen (extendChoice c) n e.2 = true) := by
  have hz := (no_conflict_of_feasible k n edges hk c hcost).1
  have none : ∀ t ∈ edges.zipIdx, conflict (extendChoice c) n t = false := by
    intro t ht
    exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz t ht)
  intro e he ⟨hu, hv⟩
  have indexed : ∃ j, (e, j) ∈ edges.zipIdx := by
    have hm : e ∈ edges.zipIdx.map Prod.fst := by simpa using he
    obtain ⟨t, ht, hp⟩ := List.mem_map.mp hm
    exact ⟨t.2, hp ▸ ht⟩
  obtain ⟨j, hj⟩ := indexed
  have h := none (e, j) hj
  simp [conflict, hu, hv] at h

private theorem reward_count_of_range_congr (f g : ℕ → Bool) (n : ℕ)
    (h : ∀ v < n, f v = g v) : (List.range n).countP f = (List.range n).countP g := by
  apply List.countP_congr
  intro v hv
  simp only [h v (List.mem_range.mp hv)]

private theorem extend_pair_agreement (n total : ℕ) (hn : n ≤ total)
    (f : Fin n → Bool) (v : ℕ) (hv : v < n) :
    extendChoice (fun w : Fin total => if h : (w : ℕ) < n then f ⟨w, h⟩ else false) v =
      extendChoice f v := by
  have ht : v < total := hv.trans_le hn
  simp [extendChoice, ht, hv]

private theorem feasible_of_conflict_free (k n : ℕ) (edges : List (ℕ × ℕ)) (hk : k ≤ n)
    (he : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) (f : Fin n → Bool)
    (hs : k ≤ (List.range n).countP (extendChoice f))
    (hind : ∀ e ∈ edges, ¬ (extendChoice f e.1 = true ∧ extendChoice f e.2 = true)) :
    Feasible (gadget k n edges) := by
  let c : Fin (gadget k n edges).1 → Bool := fun w =>
    if h : (w : ℕ) < n then f ⟨w, h⟩ else false
  have hn : n < (gadget k n edges).1 := by change n < n + 1 + edges.length; omega
  have hanchor : extendChoice c n = false := by simp [c, extendChoice, hn]
  have hcopy : ∀ e ∈ edges.zipIdx, extendChoice c (n + 1 + e.2) = extendChoice c n := by
    intro e _
    rw [hanchor]
    unfold extendChoice
    split <;> simp [c, show ¬ n + 1 + e.2 < n by omega]
  have vertex_eq : ∀ v < n, chosen (extendChoice c) n v = extendChoice f v := by
    intro v hv
    rw [chosen, hanchor, show extendChoice c v = extendChoice f v from
      extend_pair_agreement n _ (Nat.le_of_lt hn) f v hv]
    simp
  have hcount : (List.range n).countP (chosen (extendChoice c) n) =
      (List.range n).countP (extendChoice f) := reward_count_of_range_congr _ _ n vertex_eq
  have hz : edges.zipIdx.countP (conflict (extendChoice c) n) = 0 := by
    apply List.countP_eq_zero.mpr
    intro t ht
    have ht' : t.1 ∈ edges := by
      have hm : t.1 ∈ edges.zipIdx.map Prod.fst := List.mem_map.mpr ⟨t, ht, rfl⟩
      simpa using hm
    obtain ⟨hu, hv⟩ := he t.1 ht'
    unfold conflict
    rw [vertex_eq _ hu, vertex_eq _ hv]
    have hbad := hind t.1 ht'
    cases h₁ : extendChoice f t.1.1 <;> cases h₂ : extendChoice f t.1.2 <;>
      simp_all
  refine ⟨c, ?_⟩
  rw [gadget_cost_identity k n edges _ hcopy, hz, hcount]
  change n - (List.range n).countP (extendChoice f) +
      (edges.length + 2 * 0) * (n + 1) ≤ (n + 1) * edges.length + (n - k)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_comm edges.length (n + 1)]
  omega

private theorem gadget_feasible_iff (k n : ℕ) (edges : List (ℕ × ℕ)) (hk : k ≤ n)
    (he : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    Feasible (gadget k n edges) ↔ ∃ f : Fin n → Bool,
      k ≤ (List.range n).countP (extendChoice f) ∧
        ∀ e ∈ edges, ¬ (extendChoice f e.1 = true ∧ extendChoice f e.2 = true) := by
  constructor
  · rintro ⟨c, hc⟩
    let f : Fin n → Bool := fun v => chosen (extendChoice c) n v
    have hsame : ∀ v < n, extendChoice f v = chosen (extendChoice c) n v := by
      intro v hv
      simp [extendChoice, hv, f]
    refine ⟨f, ?_, ?_⟩
    · rw [reward_count_of_range_congr _ _ n hsame]
      exact (no_conflict_of_feasible k n edges hk c hc).2
    · intro e hm
      obtain ⟨hu, hv⟩ := he e hm
      rw [hsame e.1 hu, hsame e.2 hv]
      exact no_conflict_on_edges k n edges hk c hc e hm
  · rintro ⟨f, hs, hf⟩
    exact feasible_of_conflict_free k n edges hk he f hs hf

private abbrev Endpoint := Vertex × Vertex

private def blockKeys (n : ℕ) (t : (ℕ × ℕ) × ℕ) : List Endpoint :=
  let c := n + 1 + t.2
  [((n, true), (c, true)), ((t.1.1, true), (t.1.2, false)),
    ((t.1.1, true), (c, true)), ((t.1.2, true), (c, true))]

private theorem edgeBlock_keys (n weight bound : ℕ) (t : (ℕ × ℕ) × ℕ) :
    (edgeBlock n weight bound t).map Prod.fst = blockKeys n t := rfl

private theorem blockKeys_nodup (n : ℕ) (t : (ℕ × ℕ) × ℕ)
    (h : t.1.1 < t.1.2 ∧ t.1.2 < n) : (blockKeys n t).Nodup := by
  simp [blockKeys, List.nodup_cons, Prod.mk.injEq]
  omega

private theorem blockKeys_disjoint (n : ℕ) (a b : (ℕ × ℕ) × ℕ)
    (hab : a.1 ≠ b.1) (hidx : a.2 ≠ b.2) : (blockKeys n a).Disjoint (blockKeys n b) := by
  apply List.disjoint_left.mpr
  intro x hx hy
  simp only [blockKeys, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with h | h | h | h <;> simp only [Prod.mk.injEq, Bool.true_eq_false,
      Bool.false_eq_true, and_false] at h
  all_goals first
    | apply hidx; omega
    | apply hab; exact Prod.ext h.1.1 h.2.1

private theorem reward_block_disjoint (n v : ℕ) (t : (ℕ × ℕ) × ℕ)
    (ht : t.1.2 < n) : (reward n v).1 ∉ blockKeys n t := by
  simp [reward, blockKeys, Prod.mk.injEq]
  omega

private theorem zip_index_ne {edges : List (ℕ × ℕ)} {a b : (ℕ × ℕ) × ℕ}
    (ha : a ∈ edges.zipIdx) (hb : b ∈ edges.zipIdx) (hne : a ≠ b) : a.2 ≠ b.2 := by
  intro hidx
  obtain ⟨_, hia, ea⟩ := List.mem_zipIdx ha
  obtain ⟨_, hib, eb⟩ := List.mem_zipIdx hb
  apply hne
  apply Prod.ext _ hidx
  simp only [Nat.sub_zero] at ea eb
  have ea' : a.1 = edges[b.2] := by simpa only [hidx] using ea
  exact ea'.trans eb.symm

private theorem zip_edge_ne {edges : List (ℕ × ℕ)} (hn : edges.Nodup)
    {a b : (ℕ × ℕ) × ℕ} (ha : a ∈ edges.zipIdx) (hb : b ∈ edges.zipIdx)
    (hne : a ≠ b) : a.1 ≠ b.1 := by
  intro heq
  obtain ⟨_, hia, ea⟩ := List.mem_zipIdx ha
  obtain ⟨_, hib, eb⟩ := List.mem_zipIdx hb
  have hget : edges[a.2] = edges[b.2] := by
    simpa only [Nat.sub_zero] using ea.symm.trans (heq.trans eb)
  have hi : a.2 = b.2 := (List.Nodup.getElem_inj_iff hn).mp hget
  exact zip_index_ne ha hb hne hi

private theorem gadget_keys_nodup (k n : ℕ) (edges : List (ℕ × ℕ)) (hn : edges.Nodup)
    (he : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) :
    ((gadget k n edges).2.1.map Prod.fst).Nodup := by
  change (((List.range n).map (reward n) ++
    edges.zipIdx.flatMap (edgeBlock n (n + 1) ((n + 1) * edges.length + (n - k)))).map
      Prod.fst).Nodup
  rw [List.map_append, List.map_flatMap]
  simp only [edgeBlock_keys, List.map_map]
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_range.map (fun u v huv => congrArg (fun p => p.1.1) huv)
  · apply List.nodup_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro t ht
      have hm : t.1 ∈ edges := by
        have h : t.1 ∈ edges.zipIdx.map Prod.fst := List.mem_map.mpr ⟨t, ht, rfl⟩
        simpa using h
      exact blockKeys_nodup n t (he t.1 hm)
    · have hzip : edges.zipIdx.Nodup := by
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj hij hsame
        have hs := congrArg Prod.snd hsame
        simp only [List.getElem_zipIdx, Nat.zero_add] at hs
        omega
      apply hzip.pairwise_of_forall_ne
      intro a ha b hb hab
      exact blockKeys_disjoint n a b (zip_edge_ne hn ha hb hab) (zip_index_ne ha hb hab)
  · intro a ha b hb hab
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨t, ht, hk⟩ := List.mem_flatMap.mp hb
    have hm : t.1 ∈ edges := by
      have h : t.1 ∈ edges.zipIdx.map Prod.fst := List.mem_map.mpr ⟨t, ht, rfl⟩
      simpa using h
    apply reward_block_disjoint n v t (he t.1 hm).2
    change (Prod.fst ∘ reward n) v ∈ blockKeys n t
    rw [hab]
    exact hk

private theorem gadget_key_properties (k n : ℕ) (edges : List (ℕ × ℕ))
    (he : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (e : Endpoint)
    (hm : e ∈ (gadget k n edges).2.1.map Prod.fst) :
    e.1.2 = true ∧ e.1.1 ≤ n ∧ e.2.1 < (gadget k n edges).1 ∧
      (e.2.2 = true → n < e.2.1) := by
  change e ∈ ((List.range n).map (reward n) ++
    edges.zipIdx.flatMap (edgeBlock n (n + 1) ((n + 1) * edges.length + (n - k)))).map
      Prod.fst at hm
  rw [List.map_append, List.map_flatMap] at hm
  simp only [edgeBlock_keys, List.map_map] at hm
  rcases List.mem_append.mp hm with hreward | hblocks
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hreward
    have hv' := List.mem_range.mp hv
    change true = true ∧ v ≤ n ∧ n < n + 1 + edges.length ∧ (false = true → n < n)
    simp only [Bool.false_eq_true, false_implies, and_true, true_and]
    omega
  · obtain ⟨t, ht, hekey⟩ := List.mem_flatMap.mp hblocks
    have ht' : t.1 ∈ edges := by
      have h : t.1 ∈ edges.zipIdx.map Prod.fst := List.mem_map.mpr ⟨t, ht, rfl⟩
      simpa using h
    have hu := (he t.1 ht').1
    have hv := (he t.1 ht').2
    have hj := (List.mem_zipIdx ht).2.1
    simp only [Nat.zero_add] at hj
    simp only [blockKeys, List.mem_cons, List.not_mem_nil, or_false] at hekey
    rcases hekey with rfl | rfl | rfl | rfl <;>
      change true = true ∧ _ ≤ n ∧ _ < n + 1 + edges.length ∧ (_ = true → n < _) <;>
      simp only [Bool.false_eq_true, false_implies, true_implies, and_true, true_and] <;> omega

private theorem gadget_wellFormed (k n : ℕ) (edges : List (ℕ × ℕ)) (hn : edges.Nodup)
    (he : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) : WellFormed (gadget k n edges) := by
  refine ⟨gadget_keys_nodup k n edges hn he, ?_⟩
  intro e hm
  have hmkeys : e.1 ∈ (gadget k n edges).2.1.map Prod.fst := List.mem_map.mpr ⟨e, hm, rfl⟩
  obtain ⟨hbool, hleft, hright, hrightTrue⟩ := gadget_key_properties k n edges he e.1 hmkeys
  have htotal : n < (gadget k n edges).1 := by change n < n + 1 + edges.length; omega
  refine ⟨hleft.trans_lt htotal, hright, ?_, ?_⟩
  · intro hsame
    have hsameBool : e.1.2.2 = true := by rw [← hsame]; exact hbool
    have hlt := hrightTrue hsameBool
    have hsameIndex := congrArg Prod.fst hsame
    omega
  · intro hreverse
    obtain ⟨hrbool, hrleft, _, _⟩ :=
      gadget_key_properties k n edges he (e.1.2, e.1.1) hreverse
    change e.1.2.1 ≤ n at hrleft
    have hlt := hrightTrue hrbool
    exact (Nat.not_lt_of_ge hrleft) hlt

private theorem range_choice_count_eq_fin_card (n : ℕ) (f : Fin n → Bool) :
    (List.range n).countP (extendChoice f) =
      ((Finset.univ : Finset (Fin n)).filter fun v => f v = true).card := by
  have hr : (List.finRange n).map (fun v : Fin n => (v : ℕ)) = List.range n := by
    apply List.ext_getElem <;> simp
  have hx : (fun v : Fin n => extendChoice f v) = f := by
    funext v
    simp [extendChoice, v.isLt]
  rw [← hr, List.countP_map]
  change (List.finRange n).countP (fun v : Fin n => extendChoice f v) = _
  rw [hx, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter f)]
  simp

open Cslib.Complexity.Karp (toGraph)

private theorem liftedEdges_bounds (n : ℕ) (bits : List Bool) :
    ∀ e ∈ liftedEdges n bits, e.1 < e.2 ∧ e.2 < n := by
  intro e he
  exact Cslib.Complexity.Karp.mem_pairs.mp (List.mem_filter.mp he).1

private theorem chosen_set_independent (n : ℕ) (bits : List Bool) (f : Fin n → Bool)
    (hf : ∀ e ∈ liftedEdges n bits,
      ¬ (extendChoice f e.1 = true ∧ extendChoice f e.2 = true)) :
    (toGraph n bits).IsIndepSet ((Finset.univ : Finset (Fin n)).filter fun v => f v = true) := by
  intro u hu v hv hne hadj
  have hfu : f u = true := (Finset.mem_filter.mp hu).2
  have hfv : f v = true := (Finset.mem_filter.mp hv).2
  have hneq : (u : ℕ) ≠ v := Fin.val_ne_of_ne hne
  rcases Nat.lt_or_gt_of_ne hneq with huv | hvu
  · have he : ((u : ℕ), (v : ℕ)) ∈ liftedEdges n bits := by
      exact List.mem_filter.mpr ⟨Cslib.Complexity.Karp.mem_pairs.mpr ⟨huv, v.isLt⟩, hadj.2⟩
    apply hf _ he
    simpa [extendChoice, u.isLt, v.isLt] using And.intro hfu hfv
  · have he : ((v : ℕ), (u : ℕ)) ∈ liftedEdges n bits := by
      refine List.mem_filter.mpr ⟨Cslib.Complexity.Karp.mem_pairs.mpr ⟨hvu, u.isLt⟩, ?_⟩
      simpa only [Cslib.Complexity.Karp.adjBits_comm] using hadj.2
    apply hf _ he
    simpa [extendChoice, u.isLt, v.isLt] using And.intro hfv hfu

private theorem independent_set_conflict_free (n : ℕ) (bits : List Bool)
    (s : Finset (Fin n)) (hs : (toGraph n bits).IsIndepSet s) :
    ∀ e ∈ liftedEdges n bits, ¬ (extendChoice (fun v => decide (v ∈ s)) e.1 = true ∧
      extendChoice (fun v => decide (v ∈ s)) e.2 = true) := by
  intro e he ⟨hu, hv⟩
  obtain ⟨hordered, hbound⟩ := liftedEdges_bounds n bits e he
  have hubound : e.1 < n := hordered.trans hbound
  have hu' : (⟨e.1, hubound⟩ : Fin n) ∈ s := by simpa [extendChoice, hubound] using hu
  have hv' : (⟨e.2, hbound⟩ : Fin n) ∈ s := by simpa [extendChoice, hbound] using hv
  apply hs hu' hv'
  · exact fun h => Nat.ne_of_lt hordered (congrArg Fin.val h)
  · exact ⟨fun h => Nat.ne_of_lt hordered (congrArg Fin.val h), (List.mem_filter.mp he).2⟩

private theorem gadget_feasible_independent_set (k n : ℕ) (bits : List Bool) (hk : k ≤ n) :
    Feasible (gadget k n (liftedEdges n bits)) ↔ ∃ s, (toGraph n bits).IsNIndepSet k s := by
  have he : ∀ e ∈ liftedEdges n bits, e.1 < n ∧ e.2 < n := by
    intro e he
    obtain ⟨huv, hv⟩ := liftedEdges_bounds n bits e he
    exact ⟨huv.trans hv, hv⟩
  rw [gadget_feasible_iff k n _ hk he]
  constructor
  · rintro ⟨f, hf, he⟩
    let s := (Finset.univ : Finset (Fin n)).filter fun v => f v = true
    have hcard : k ≤ s.card := by simpa [s, range_choice_count_eq_fin_card] using hf
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨t, ?_, htcard⟩
    exact (chosen_set_independent n bits f he).mono (Finset.coe_subset.mpr hts)
  · rintro ⟨s, hs⟩
    refine ⟨fun v => decide (v ∈ s), ?_, independent_set_conflict_free n bits s hs.isIndepSet⟩
    rw [range_choice_count_eq_fin_card]
    simp only [decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact le_of_eq hs.card_eq.symm

open MetaMathlibExt.BitstringEncoding

private def noInstance : Instance := (1, [(((0, true), (0, false)), 1)], 0)

/-- Map the canonical Independent Set input `1^k 0 1^n 0 b`, with one adjacency bit for each
ordered pair `u < v < n`, to a paired minimum-cut instance. Write `m` for the number of graph
edges, `M = n + 1`, and `B = M*m + (n-k)`. The target has an anchor pair at `n`, a fresh auxiliary
pair at `n+1+j` for edge `j`, and the original `n` pairs. It has a unit edge from each original
true vertex to the anchor's false vertex. For edge `(u,v)` with auxiliary index `c`, add the
anchor-to-auxiliary true-side edge of weight `B+1` and the three weight-`M` edges
`(u,true)-(v,false)`, `(u,true)-(c,true)`, `(v,true)-(c,true)`. Use cost bound `B`.

Undecodable inputs, wrong adjacency-bit counts and `k > n` map to a fixed rejected instance.
The construction is derived here. -/
public def independentSetToPairedMinCut (x : List Bool) : List Bool :=
  match Cslib.Complexity.Karp.decodeKG x with
  | none => bitEncode noInstance
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then bitEncode (instanceOf k n bits)
      else bitEncode noInstance

private theorem noInstance_rejected : pairedMinCutDec (bitEncode noInstance) = false := by decide

private theorem instance_accepted_iff (k n : ℕ) (bits : List Bool) (hk : k ≤ n) :
    pairedMinCutDec (bitEncode (instanceOf k n bits)) = true ↔
      ∃ s, (toGraph n bits).IsNIndepSet k s := by
  rw [← gadget_eq_instance, pairedMinCutDec_bitEncode_iff,
    gadget_feasible_independent_set k n bits hk]
  have hn : (liftedEdges n bits).Nodup := (Cslib.Complexity.Karp.pairs_nodup n).filter _
  have hw := gadget_wellFormed k n _ hn (liftedEdges_bounds n bits)
  simp only [hw, true_and]

/-- The Independent Set instance map preserves the decision on every bit string. In particular,
malformed input and requested cardinalities greater than the number of vertices are rejected.
The proof establishes target well-formedness as well as the correspondence of feasible choices.
This is an acceptance-preservation theorem; it does not assert a polynomial runtime. -/
public theorem independentSetDec_eq_pairedMinCutDec (x : List Bool) :
    Cslib.Complexity.Karp.indSetDec x = pairedMinCutDec (independentSetToPairedMinCut x) := by
  classical
  cases hd : Cslib.Complexity.Karp.decodeKG x with
  | none =>
    rw [Cslib.Complexity.Karp.indSetDec,
      Cslib.Complexity.Karp.kgDec_of_decodeKG_eq_none hd]
    simp [independentSetToPairedMinCut, hd, noInstance_rejected]
  | some i =>
    rcases i with ⟨k, n, bits⟩
    have hx := Cslib.Complexity.Karp.decodeKG_eq_some_iff.mp hd
    subst x
    simp only [independentSetToPairedMinCut, Cslib.Complexity.Karp.decodeKG_encodeKG]
    by_cases hlen : bits.length = (pairs n).length
    · by_cases hk : k ≤ n
      · rw [ite_eq_left ⟨hlen, hk⟩]
        apply Bool.eq_iff_iff.mpr
        rw [Cslib.Complexity.Karp.indSetDec, Cslib.Complexity.Karp.kgDec_encodeKG_eq_true,
          instance_accepted_iff k n bits hk]
        simp only [hlen, true_and]
      · have hnone : ¬ ∃ s, (toGraph n bits).IsNIndepSet k s := by
          rintro ⟨s, hs⟩
          apply hk
          rw [← hs.card_eq]
          exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
        rw [ite_eq_right (by simp [hk])]
        apply Bool.eq_iff_iff.mpr
        rw [Cslib.Complexity.Karp.indSetDec, Cslib.Complexity.Karp.kgDec_encodeKG_eq_true,
          noInstance_rejected]
        simp [hnone]
    · rw [ite_eq_right (by simp [hlen])]
      apply Bool.eq_iff_iff.mpr
      rw [Cslib.Complexity.Karp.indSetDec, Cslib.Complexity.Karp.kgDec_encodeKG_eq_true,
        noInstance_rejected]
      simp [hlen]

/-- On a valid unary graph input, the paired-cut map emits the explicit anchor-copy gadget.
The auxiliary pair for the `j`th graph edge has index `n+1+j`; `M=n+1` is the conflict penalty,
and `B=M*m+(n-k)` is the decision bound, with `m` the number of true adjacency bits. -/
public theorem independentSetToPairedMinCut_valid (k n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) (hk : k ≤ n) :
    let found := (pairs n).filter fun e => adjBits n bits e.1 e.2
    let M := n + 1
    let B := M * found.length + (n - k)
    let target : Instance := (n + 1 + found.length,
      (List.range n).map (fun v => (((v, true), (n, false)), 1)) ++
        found.zipIdx.flatMap (fun t =>
          let c := n + 1 + t.2
          [(((n, true), (c, true)), B + 1), (((t.1.1, true), (t.1.2, false)), M),
            (((t.1.1, true), (c, true)), M), (((t.1.2, true), (c, true)), M)]), B)
    independentSetToPairedMinCut (Cslib.Complexity.Karp.encodeKG k n bits) = bitEncode target := by
  dsimp only
  simp only [independentSetToPairedMinCut, Cslib.Complexity.Karp.decodeKG_encodeKG]
  rw [ite_eq_left (show bits.length = (pairs n).length ∧ k ≤ n from ⟨hlen, hk⟩)]
  rfl

/-- Undecodable Independent Set input maps to the fixed rejected one-pair instance. -/
public theorem independentSetToPairedMinCut_of_decode_none (x : List Bool)
    (hx : Cslib.Complexity.Karp.decodeKG x = none) :
    independentSetToPairedMinCut x =
      bitEncode ((1, [(((0, true), (0, false)), 1)], 0) : Instance) := by
  simp only [independentSetToPairedMinCut, hx]
  rfl

/-- A wrong adjacency-bit count or impossible cardinality maps to the fixed rejected instance. -/
public theorem independentSetToPairedMinCut_invalid (k n : ℕ) (bits : List Bool)
    (h : ¬ (bits.length = (pairs n).length ∧ k ≤ n)) :
    independentSetToPairedMinCut (Cslib.Complexity.Karp.encodeKG k n bits) =
      bitEncode ((1, [(((0, true), (0, false)), 1)], 0) : Instance) := by
  simp only [independentSetToPairedMinCut, Cslib.Complexity.Karp.decodeKG_encodeKG, ite_eq_right h]
  rfl

end CSLibExt.Complexity.NPComplete.PairedMinCut
