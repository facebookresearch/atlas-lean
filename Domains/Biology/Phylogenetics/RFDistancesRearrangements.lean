/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.Complexity.NPComplete.NNIDistanceDefs
import Mathlib.Order.Interval.Finset.Nat

/-!
# Robinson–Foulds distances of path rearrangements

Contract each hanging subtree to a block. Read the blocks along the original path as
`Cₘ, …, C₁, B₁, …, Bₙ`. After cutting between `C₁` and `B₁` and reconnecting at the
far ends, the same cyclic list starts at `B₁`. For SPR the first block is the entire
pruned subtree. A path edge cuts this cyclic list at two gaps: the starting gap and
one further gap. An edge strictly inside a hanging subtree never separates two whole
blocks on both sides. We work with actual trees and their clusters, not a count of
edges supplied as a parameter.
-/

@[expose] public section

namespace Biology.Phylogenetics.PathRearrangement

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

private def band (p : X → Fin N) (l u : ℕ) : Finset X :=
  Finset.univ.filter fun x => l ≤ (p x).val ∧ (p x).val < u

private def cut (p : X → Fin N) (s j : ℕ) : Finset X := band p (min s j) (max s j)

private def block (p : X → Fin N) (i : Fin N) : Finset X :=
  Finset.univ.filter fun x => p x = i

private def Pendant (p : X → Fin N) (C : Finset X) : Prop :=
  ∃ i, (∀ x ∈ C, p x = i) ∨ (∀ x ∉ C, p x = i)

/-- **End reconnection of a path of hanging subtrees, in split coordinates.**
Let `T,U` be unrooted binary trees with the same finite set of taxa.
Let `p` assign each taxon a block number in `0,…,N−1`, and let `s` be a gap index.
The relation holds exactly under the following conditions:
* `p` is surjective: every hanging subtree has a taxon.
* There is an outgroup taxon `a` from which `T` displays every individual block except the last.
* From the same `a`, `T` displays every nonempty proper prefix of the original block order.
* From `a`, `U` retains every cluster of `T` contained in a block or with complement in a block.
* For every `j < N` other than `s`, `U` displays from `a` the blocks with indices in the
  half-open interval `[min(s,j), max(s,j))`.

For `0 < s < N`, the last condition reads the cyclic order starting at `s` instead of zero.
For `s = 1`, the nontrivial SPR interpretation requires at least three blocks on the other arm.
For TBR each arm has at least two blocks and at least one arm has more than two. The display
conditions alone do not exclude an unchanged tree in the smaller cases.
No changed-split count is part of the definition.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, *Consequences of common topological
rearrangements for partition trees in phylogenomic inference*, J. Comput. Biol. 22 (2015),
§2.2, Figs. 1–3, https://doi.org/10.1089/cmb.2015.0146. -/
def IsEndReconnection (T U : UnrootedBinaryTree X) (p : X → Fin N) (s : ℕ) : Prop :=
  Function.Surjective p ∧ ∃ a : X,
    (∀ i : Fin N, i.val + 1 < N → (Finset.univ.filter fun x => p x = i) ∈ clusterSet T a) ∧
    (∀ j, 0 < j → j < N → (Finset.univ.filter fun x => (p x).val < j) ∈ clusterSet T a) ∧
    (∀ C ∈ clusterSet T a, (∃ i, (∀ x ∈ C, p x = i) ∨ (∀ x ∉ C, p x = i)) →
      C ∈ clusterSet U a) ∧
    ∀ j, j < N → j ≠ s → (Finset.univ.filter fun x =>
      min s j ≤ (p x).val ∧ (p x).val < max s j) ∈ clusterSet U a

omit [DecidableEq X] in
private theorem mem_band {p : X → Fin N} {l u : ℕ} {x : X} :
    x ∈ band p l u ↔ l ≤ (p x).val ∧ (p x).val < u := by simp [band]

omit [Fintype X] [DecidableEq X] in
private theorem representative {p : X → Fin N} (hp : Function.Surjective p) {i : ℕ}
    (hi : i < N) : ∃ x, (p x).val = i := by
  obtain ⟨x, hx⟩ := hp ⟨i, hi⟩
  exact ⟨x, congrArg Fin.val hx⟩

-- A cluster meeting several blocks on both sides must be one of the spine edges.
private theorem old_prefix {p : X → Fin N} {T : UnrootedBinaryTree X} {a : X}
    (hb : ∀ i : Fin N, i.val + 1 < N → block p i ∈ clusterSet T a)
    (hf : ∀ j, 0 < j → j < N → band p 0 j ∈ clusterSet T a)
    {C : Finset X} (hC : C ∈ clusterSet T a) (hn : ¬ Pendant p C) :
    ∃ j ∈ Finset.Icc 2 (N - 2), C = band p 0 j := by
  have H := isBinaryHierarchy_clusterSet T a
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image C (fun t => (p t).val) (H.2.1 C hC).1
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ C, p y ≠ p x := by
    by_contra! h
    exact hn ⟨p x, Or.inl h⟩
  have hylt : (p y).val < (p x).val := lt_of_le_of_ne (hmax y hy) (fun e => hy' (Fin.ext e))
  have pref := hf (p x).val (by omega) (p x).isLt
  have hsub : band p 0 (p x).val ⊆ C := by
    rcases H.2.2.2.1 C hC _ pref with h | h | h
    · exact absurd (mem_band.mp (h hx)).2 (lt_irrefl _)
    · exact h
    · exact (Finset.disjoint_left.mp h hy (mem_band.mpr ⟨Nat.zero_le _, hylt⟩)).elim
  have hroom : (p x).val + 1 < N := by
    by_contra! h
    apply hn
    refine ⟨p x, Or.inr fun z hz => Fin.ext ?_⟩
    have hnlt : ¬ (p z).val < (p x).val := fun hlt => hz (hsub (mem_band.mpr ⟨Nat.zero_le _, hlt⟩))
    have := (p z).isLt
    omega
  have hxB : x ∈ block p (p x) := by simp [block]
  have hbsub : block p (p x) ⊆ C := by
    rcases H.2.2.2.1 C hC _ (hb (p x) hroom) with h | h | h
    · exact (hy' (by simpa [block] using h hy)).elim
    · exact h
    · exact (Finset.disjoint_left.mp h hx hxB).elim
  have he : C = band p 0 ((p x).val + 1) := by
    ext z
    rw [mem_band]
    constructor
    · exact fun hz => ⟨Nat.zero_le _, Nat.lt_succ_of_le (hmax z hz)⟩
    · rintro ⟨-, hz⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with h | h
      · exact hsub (mem_band.mpr ⟨Nat.zero_le _, h⟩)
      · exact hbsub (by simpa [block] using (Fin.ext h : p z = p x))
  refine ⟨(p x).val + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, he⟩
  by_contra! h
  apply hn
  refine ⟨⟨N - 1, by omega⟩, Or.inr fun z hz => Fin.ext ?_⟩
  have hz' : ¬ (p z).val < (p x).val + 1 := fun hlt => hz (he ▸ mem_band.mpr ⟨Nat.zero_le _, hlt⟩)
  have := (p z).isLt
  change (p z).val = N - 1
  omega

omit [DecidableEq X] in
private theorem endpoints {p : X → Fin N} (hp : Function.Surjective p)
    {l u l' u' : ℕ} (h : l < u) (hu : u ≤ N) (hs : band p l u ⊆ band p l' u') :
    l' ≤ l ∧ u ≤ u' := by
  obtain ⟨x, hx⟩ := representative hp (show l < N by omega)
  obtain ⟨y, hy⟩ := representative hp (show u - 1 < N by omega)
  have hx' : x ∈ band p l u := mem_band.mpr ⟨by omega, by omega⟩
  have hy' : y ∈ band p l u := mem_band.mpr ⟨by omega, by omega⟩
  have h₁ := (mem_band.mp (hs hx')).1
  have h₂ := (mem_band.mp (hs hy')).2
  omega

-- The intervals not incident to gap zero have two distinct blocks on either side.
omit [DecidableEq X] in
private theorem not_pendant {p : X → Fin N} (hp : Function.Surjective p)
    {l u : ℕ} (hl : 0 < l) (hw : l + 1 < u) (hu : u < N) : ¬ Pendant p (band p l u) := by
  obtain ⟨x, hx⟩ := representative hp (show l < N by omega)
  obtain ⟨y, hy⟩ := representative hp (show l + 1 < N by omega)
  obtain ⟨z, hz⟩ := representative hp (show 0 < N by omega)
  obtain ⟨w, hw'⟩ := representative hp hu
  rintro ⟨i, h | h⟩
  · have h₁ := congrArg Fin.val (h x (mem_band.mpr ⟨by omega, by omega⟩))
    have h₂ := congrArg Fin.val (h y (mem_band.mpr ⟨by omega, by omega⟩))
    omega
  · have h₁ := congrArg Fin.val (h z (fun hm => by have := (mem_band.mp hm).1; omega))
    have h₂ := congrArg Fin.val (h w (fun hm => by have := (mem_band.mp hm).2; omega))
    omega

private theorem count {p : X → Fin N} {s : ℕ} (hs : 0 < s) (hN : s + 2 < N)
    {T U : UnrootedBinaryTree X} (move : IsEndReconnection T U p s) (r : X) :
    rfDist r T U = 2 * ((s - 2) + (N - s - 2)) := by
  obtain ⟨hp, a, hb, hpre, hkeep, hnew⟩ := move
  have hf : ∀ j, 0 < j → j < N → band p 0 j ∈ clusterSet T a := by
    simpa [band] using hpre
  let A := clusterSet T a
  let B := clusterSet U a
  let old := (Finset.Icc 2 (N - 2)).erase s
  let left := Finset.Ico 1 (s - 1)
  let right := Finset.Ico (s + 2) N
  let fresh := left ∪ right
  have upper : (A \ B).card ≤ old.card := by
    apply le_trans (Finset.card_le_card (t := old.image (band p 0)) ?_) Finset.card_image_le
    intro C hC
    obtain ⟨hA, hB⟩ := Finset.mem_sdiff.mp hC
    obtain ⟨j, hj, rfl⟩ := old_prefix (T := T) (a := a) (p := p) hb hf hA
      (fun hc => hB (hkeep C hA hc))
    refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨?_, hj⟩, rfl⟩
    rintro rfl
    exact hB (by simpa [band] using hnew 0 (by omega) (by omega))
  have bounds {j : ℕ} (hj : j ∈ fresh) :
      0 < min s j ∧ min s j + 1 < max s j ∧ max s j < N := by
    change j ∈ Finset.Ico 1 (s - 1) ∪ Finset.Ico (s + 2) N at hj
    simp only [Finset.mem_union, Finset.mem_Ico] at hj
    omega
  have inj : Set.InjOn (cut p s) (↑fresh : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨-, hiw, hin⟩ := bounds hi
    obtain ⟨-, hjw, hjn⟩ := bounds hj
    have h₁ := endpoints hp (Nat.lt_of_succ_lt hiw) hin.le (show band p (min s i) (max s i) ⊆
      band p (min s j) (max s j) from he.le)
    have h₂ := endpoints hp (Nat.lt_of_succ_lt hjw) hjn.le (show band p (min s j) (max s j) ⊆
      band p (min s i) (max s i) from he.ge)
    omega
  have lower : fresh.card ≤ (B \ A).card := by
    rw [← Finset.card_image_of_injOn inj]
    apply Finset.card_le_card
    intro C hC
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hl, hw, hu⟩ := bounds hj
    refine Finset.mem_sdiff.mpr ⟨hnew j (by omega) (by omega), fun hA => ?_⟩
    obtain ⟨k, hk, he⟩ := old_prefix (T := T) (a := a) (p := p) hb hf hA (not_pendant hp hl hw hu)
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨x, hx⟩ := representative hp (show 0 < N by omega)
    have hm : x ∈ cut p s j := he ▸ mem_band.mpr ⟨Nat.zero_le _, by omega⟩
    have := (mem_band.mp hm).1
    omega
  have cFresh : fresh.card = (s - 2) + (N - s - 2) := by
    have hd : Disjoint left right := Finset.disjoint_left.mpr fun j hj hk => by
      have := (Finset.mem_Ico.mp hj).2
      have := (Finset.mem_Ico.mp hk).1
      omega
    simp only [fresh, Finset.card_union_of_disjoint hd, left, right, Nat.card_Ico]
    omega
  have cOld : old.card = (s - 2) + (N - s - 2) := by
    by_cases h : 2 ≤ s
    · have hm : s ∈ Finset.Icc 2 (N - 2) := Finset.mem_Icc.mpr ⟨h, by omega⟩
      simp only [old, Finset.card_erase_of_mem hm, Nat.card_Icc]
      omega
    · have hm : s ∉ Finset.Icc 2 (N - 2) := fun h' => h (Finset.mem_Icc.mp h').1
      simp only [old, Finset.erase_eq_of_notMem hm, Nat.card_Icc]
      omega
  have hT := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet T a)
  have hU := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet U a)
  have eqCard : A.card = B.card := by dsimp [A, B]; omega
  have e₁ := Finset.card_sdiff_add_card_inter A B
  have e₂ := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at e₂
  have hd : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  rw [rfDist_eq_rfDist r a, rfDist]
  change ((A \ B) ∪ (B \ A)).card = _
  rw [Finset.card_union_of_disjoint hd]
  omega

/-- **RF distance of a tree bisection and reconnection.**
Let `T,U` be unrooted binary trees on the same finite taxon set, and let `a` be any taxon.
Assume `m ≥ 2`.
Assume `n > 2`.
Assume `p` presents an end reconnection at gap `m`: the nonempty hanging subtrees in `T`
are ordered `Cₘ,…,C₁,B₁,…,Bₙ`, and `U` reconnects at `Cₘ` and `Bₙ` while retaining the
hanging subtrees, in the split sense of `IsEndReconnection`.
Then the RF distance is `2(n+m−4)`; the source orders `m ≤ n` without loss of generality.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, J. Comput. Biol. 22 (2015),
§2.2, Fig. 3, https://doi.org/10.1089/cmb.2015.0146. -/
theorem rfDist_tbr {n m : ℕ} (hm : 2 ≤ m) (hn : 2 < n)
    {T U : UnrootedBinaryTree X} {p : X → Fin (m + n)} (move : IsEndReconnection T U p m)
    (a : X) : rfDist a T U = 2 * (n + m - 4) := by
  rw [count (by omega) (by omega) move]
  omega

/-- **RF distance of a subtree prune and regraft.**
Let `T,U` be unrooted binary trees on the same finite taxon set, and let `a` be any taxon.
Assume `n ≥ 3`.
Assume `p` presents an end reconnection at gap one: `A,B₁,…,Bₙ` are the nonempty hanging
subtrees in order in `T`, and `U` prunes `A` from the first end and regrafts it beside `Bₙ`,
preserving the hanging subtrees in the split sense of `IsEndReconnection`.
Then the RF distance is `2(n−2)`, including when `A` is a single leaf.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, J. Comput. Biol. 22 (2015),
§2.2, Fig. 2, https://doi.org/10.1089/cmb.2015.0146. -/
theorem rfDist_spr {n : ℕ} (hn : 3 ≤ n) {T U : UnrootedBinaryTree X}
    {p : X → Fin (1 + n)} (move : IsEndReconnection T U p 1) (a : X) :
    rfDist a T U = 2 * (n - 2) := by
  rw [count (by decide) (by omega) move]
  omega

/-- **RF distance of a nearest-neighbour interchange.**
Let `T,U` be unrooted binary trees on the same finite taxon set, and let `a` be any taxon.
Assume `p` presents an end reconnection at gap one of four nonempty subtrees `A,B,C,D`:
`T` displays `AB|CD`, and `U` regrafts to display `AD|BC`, preserving all four subtrees
as in `IsEndReconnection`. Interchanging `C,D` gives the other NNI.
Then the RF distance is two.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, J. Comput. Biol. 22 (2015),
§2.2, Fig. 1, https://doi.org/10.1089/cmb.2015.0146. -/
theorem rfDist_nni {T U : UnrootedBinaryTree X} {p : X → Fin 4}
    (move : IsEndReconnection T U p 1) (a : X) : rfDist a T U = 2 :=
  rfDist_spr (n := 3) (by decide) move a

section GraphNNI

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.NNIDistance

variable {V : Type} {G : SimpleGraph V}

-- Deleting an edge does not disconnect a vertex from its nearer endpoint: a shortest walk
-- to that endpoint cannot visit the other one.
private theorem avoid_edge {o i x : V} (hc : G.Connected) (hne : o ≠ i)
    (h : G.dist x i ≤ G.dist x o) : (G.deleteEdges {s(o, i)}).Reachable x i := by
  classical
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x i
  apply reachable_deleteEdges_iff_exists_walk.mpr
  refine ⟨w, fun he => ?_⟩
  have hm := w.fst_mem_support_of_mem_edges he
  have := w.length_takeUntil_lt_length hm hne
  have := SimpleGraph.dist_le (w.takeUntil o hm)
  omega

private def shore (G : SimpleGraph V) (o i : V) : Set V := {x | G.dist x i < G.dist x o}

private theorem shore_reach {o i x : V} (ht : G.IsTree) (h : G.Adj o i) :
    x ∈ shore G o i ↔ (G.deleteEdges {s(o, i)}).Reachable x i := by
  constructor
  · exact fun hx => avoid_edge ht.connected h.ne (le_of_lt hx)
  · intro ri
    by_contra hn
    have ro := avoid_edge ht.connected h.ne.symm (le_of_not_gt hn)
    rw [show s(i, o) = s(o, i) from Sym2.eq_swap] at ro
    exact (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic h) (ro.symm.trans ri)

-- The indicated oriented edge is the sole crossing from outside the set to inside it.
private structure Crossing (G : SimpleGraph V) (P : Set V) (o i : V) : Prop where
  adj : G.Adj o i
  outside : o ∉ P
  inside : i ∈ P
  only : ∀ x y, G.Adj x y → x ∉ P → y ∈ P → x = o ∧ y = i

private theorem shore_crossing {o i : V} (ht : G.IsTree) (h : G.Adj o i) :
    Crossing G (shore G o i) o i := by
  have ho : o ∉ shore G o i := by simp [shore]
  have hi : i ∈ shore G o i := by simp [shore, dist_eq_one_iff_adj.mpr h.symm]
  refine ⟨h, ho, hi, fun x y hxy hx hy => ?_⟩
  by_cases he : s(x, y) = s(o, i)
  · rcases Sym2.eq_iff.mp he with e | ⟨rfl, rfl⟩
    · exact e
    · exact (hx hi).elim
  · have ha : (G.deleteEdges {s(o, i)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
    exact (hx ((shore_reach ht h).mpr (ha.reachable.trans ((shore_reach ht h).mp hy)))).elim

private theorem along {P : Set V} (hh : ∀ x y, G.Adj x y → (x ∈ P ↔ y ∈ P))
    {x y : V} (r : G.Reachable x y) : x ∈ P ↔ y ∈ P := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hh _ _ h).trans ih

private theorem Crossing.eq_shore {P : Set V} {o i : V} (h : Crossing G P o i) (ht : G.IsTree) :
    P = shore G o i := by
  have const : ∀ x y, (G.deleteEdges {s(o, i)}).Adj x y → (x ∈ P ↔ y ∈ P) := by
    intro x y hxy
    obtain ⟨ha, hn⟩ := deleteEdges_adj.mp hxy
    have hne : s(x, y) ≠ s(o, i) := hn
    have k₁ := h.only x y ha
    have k₂ := h.only y x ha.symm
    grind [Sym2.eq_iff]
  ext x
  rw [shore_reach ht h.adj]
  constructor
  · intro hx
    by_contra hn
    have hs := mt (shore_reach ht h.adj).mp hn
    have ro := avoid_edge ht.connected h.adj.ne.symm (le_of_not_gt hs)
    rw [show s(i, o) = s(o, i) from Sym2.eq_swap] at ro
    exact h.outside ((along const ro).mp hx)
  · exact fun r => (along const r).mpr h.inside

private theorem toward_unique {x u : V} (ht : G.IsTree) (hne : u ≠ x) :
    ∃! z, G.Adj u z ∧ x ∈ shore G u z := by
  classical
  obtain ⟨z, hz, hd⟩ := SimpleGraph.exists_parent ht.connected hne
  have hz' : x ∈ shore G u z := by change G.dist x z < G.dist x u; omega
  obtain ⟨w, hw, -⟩ := ht.connected.exists_path_of_dist x u
  have key : ∀ y, G.Adj u y → x ∈ shore G u y → y = w.penultimate := by
    intro y ha hy
    apply hw.eq_penultimate_of_mem_edges
    apply w.mem_edges_of_not_reachable_deleteEdges
    intro r
    exact (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic ha)
      (r.symm.trans ((shore_reach ht ha).mp hy))
  exact ⟨z, ⟨hz, hz'⟩, fun y hy => (key y hy.1 hy.2).trans (key z hz hz').symm⟩

private theorem side_mem {T : UnrootedBinaryTree X} {u v : T.V} (h : T.G.Adj u v) :
    edgeSide T u v ∈ edgeSplits T :=
  Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨by simp, h⟩, rfl⟩

omit [DecidableEq X] in
private theorem mem_side {T : UnrootedBinaryTree X} {x : X} {u v : T.V} :
    x ∈ edgeSide T u v ↔ (T.label x : T.V) ∈ shore T.G u v := by simp [edgeSide, shore]

private theorem cluster_of_side {T : UnrootedBinaryTree X} {C : Finset X} {a : X}
    (hs : C ∈ edgeSplits T) (ha : a ∉ C) : C ∈ clusterSet T a := by
  rw [← splitSet_eq_edgeSplits T a] at hs
  rcases Finset.mem_union.mp hs with h | h
  · exact h
  · obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp h
    exact (ha (Finset.mem_compl.mpr (notMem_of_mem_clusterSet T a hd))).elim

omit [DecidableEq X] in
private theorem side_nonempty (a : X) {T : UnrootedBinaryTree X} {u v : T.V} (h : T.G.Adj u v) :
    (edgeSide T u v).Nonempty := by
  classical
  by_cases hm : a ∈ edgeSide T u v
  · exact ⟨a, hm⟩
  · exact ((isBinaryHierarchy_clusterSet T a).2.1 _ (cluster_of_side (side_mem h) hm)).1

-- On each oriented dart only the endpoint at the cut is relocated; the other end is fixed.
open Classical in
private noncomputable def relocate (u v b c x y : V) : V :=
  if x = u ∧ y = b then v else if x = v ∧ y = c then u else x

private theorem swapped_darts {u v b c x y : V} (hub : G.Adj u b)
    (hbv : b ≠ v) (hvc : G.Adj v c) (hcu : c ≠ u) :
    (nniSwap G u v b c).Adj x y ↔ ∃ t z, G.Adj t z ∧
      x = relocate u v b c t z ∧ y = relocate u v b c z t := by
  classical
  have hbu := hub.ne.symm
  have hcv := hvc.ne.symm
  simp only [nniSwap, sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨ha, hn⟩ | ⟨hs, -⟩)
    · exact ⟨x, y, ha, by unfold relocate; split_ifs <;> grind,
        by unfold relocate; split_ifs <;> grind⟩
    · rcases hs with (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> subst x <;> subst y
      · exact ⟨v, c, hvc, by simp_all [relocate], by simp_all [relocate]⟩
      · exact ⟨c, v, hvc.symm, by simp_all [relocate], by simp_all [relocate]⟩
      · exact ⟨u, b, hub, by simp_all [relocate], by simp_all [relocate]⟩
      · exact ⟨b, u, hub.symm, by simp_all [relocate], by simp_all [relocate]⟩
  · rintro ⟨t, z, ha, rfl, rfl⟩
    unfold relocate
    split_ifs <;> grind

private theorem Crossing.transfer {P : Set V} {o i u v b c : V} (h : Crossing G P o i)
    (huv : G.Adj u v) (hub : G.Adj u b) (hbv : b ≠ v) (hvc : G.Adj v c) (hcu : c ≠ u)
    (he : s(u, v) ≠ s(o, i)) : Crossing (nniSwap G u v b c) P
      (relocate u v b c o i) (relocate u v b c i o) := by
  have same : u ∈ P ↔ v ∈ P := by
    have h₁ := h.only u v huv
    have h₂ := h.only v u huv.symm
    grind [Sym2.eq_iff]
  have keep (x y : V) : relocate u v b c x y ∈ P ↔ x ∈ P := by
    unfold relocate
    split_ifs <;> grind
  refine ⟨(swapped_darts hub hbv hvc hcu).mpr ⟨o, i, h.adj, rfl, rfl⟩,
    fun ho => h.outside ((keep o i).mp ho), (keep i o).mpr h.inside, ?_⟩
  intro x y hxy hx hy
  obtain ⟨t, z, ha, rfl, rfl⟩ := (swapped_darts hub hbv hvc hcu).mp hxy
  obtain ⟨rfl, rfl⟩ := h.only t z ha (fun ht => hx ((keep t z).mpr ht)) ((keep z t).mp hy)
  exact ⟨rfl, rfl⟩

omit [DecidableEq X] in
private theorem moved_side {T U : UnrootedBinaryTree X} {u v b c o i : T.V} (huv : T.G.Adj u v)
    (hub : T.G.Adj u b) (hbv : b ≠ v) (hvc : T.G.Adj v c) (hcu : c ≠ u)
    (φ : nniSwap T.G u v b c ≃g U.G) (hlab : ∀ x, φ (T.label x) = U.label x)
    (h : T.G.Adj o i) (he : s(u, v) ≠ s(o, i)) :
    U.G.Adj (φ (relocate u v b c o i)) (φ (relocate u v b c i o)) ∧
    edgeSide T o i = edgeSide U (φ (relocate u v b c o i)) (φ (relocate u v b c i o)) := by
  have hc := (shore_crossing T.isTree h).transfer huv hub hbv hvc hcu he
  refine ⟨φ.map_rel_iff.mpr hc.adj, ?_⟩
  ext x
  rw [mem_side, mem_side, hc.eq_shore (φ.isTree_iff.mpr U.isTree)]
  simp only [shore, Set.mem_ofPred_eq, ← hlab, φ.dist_eq]

omit [Fintype X] [DecidableEq X] in
private theorem third_arm {T : UnrootedBinaryTree X} {u v b : T.V} (hu : T.G.degree u ≠ 1)
    (hv : T.G.Adj u v) (hb : T.G.Adj u b) (hne : b ≠ v) : ∃ d, d ≠ v ∧ d ≠ b ∧ T.G.Adj u d ∧
      ∀ z, T.G.Adj u z → z = v ∨ z = b ∨ z = d := by
  classical
  let S := (T.G.neighborFinset u).erase v
  have hvm := (T.G.mem_neighborFinset u v).mpr hv
  have hbm : b ∈ S := Finset.mem_erase.mpr ⟨hne, (T.G.mem_neighborFinset u b).mpr hb⟩
  have hcard : (S.erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hbm]
    dsimp only [S]
    rw [Finset.card_erase_of_mem hvm, card_neighborFinset_eq_degree, T.degree_eq_three u hu]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  have hd' : d ∈ S.erase b := hd ▸ Finset.mem_singleton_self d
  obtain ⟨hdb, hdS⟩ := Finset.mem_erase.mp hd'
  obtain ⟨hdv, hdn⟩ := Finset.mem_erase.mp hdS
  refine ⟨d, hdv, hdb, (T.G.mem_neighborFinset u d).mp hdn, fun z hz => ?_⟩
  by_cases a : z = v
  · exact Or.inl a
  by_cases b' : z = b
  · exact Or.inr (Or.inl b')
  have hm : z ∈ S.erase b := Finset.mem_erase.mpr ⟨b',
    Finset.mem_erase.mpr ⟨a, (T.G.mem_neighborFinset u z).mpr hz⟩⟩
  exact Or.inr (Or.inr (Finset.mem_singleton.mp (hd ▸ hm)))

omit [DecidableEq X] in
private theorem arms_disjoint {T : UnrootedBinaryTree X} {u v b : T.V} (hv : T.G.Adj u v)
    (hb : T.G.Adj u b) (hne : v ≠ b) : Disjoint (edgeSide T u v) (edgeSide T u b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hux : u ≠ (T.label x : T.V) := by
    intro he
    have hs := mem_side.mp hx
    simp [shore, ← he] at hs
  obtain ⟨z, -, hz⟩ := toward_unique T.isTree hux
  exact hne ((hz v ⟨hv, mem_side.mp hx⟩).trans (hz b ⟨hb, mem_side.mp hy⟩).symm)

private theorem central_union {T : UnrootedBinaryTree X} {u v b d : T.V} (hu : T.G.degree u ≠ 1)
    (hv : T.G.Adj u v) (hb : T.G.Adj u b) (hd : T.G.Adj u d) (hbv : b ≠ v) (hdv : d ≠ v)
    (cover : ∀ z, T.G.Adj u z → z = v ∨ z = b ∨ z = d) :
    edgeSide T u b ∪ edgeSide T u d = edgeSide T v u := by
  rw [← compl_edgeSide T hv]
  ext x
  rw [Finset.mem_union, Finset.mem_compl]
  constructor
  · rintro (h | h)
    · exact Finset.disjoint_left.mp (arms_disjoint hb hv hbv) h
    · exact Finset.disjoint_left.mp (arms_disjoint hd hv hdv) h
  · intro h
    have hx : u ≠ (T.label x : T.V) := fun e => hu (e ▸ (T.label x).2)
    obtain ⟨z, ⟨hz, hm⟩, -⟩ := toward_unique T.isTree hx
    rcases cover z hz with rfl | rfl | rfl
    · exact (h (mem_side.mpr hm)).elim
    · exact Or.inl (mem_side.mpr hm)
    · exact Or.inr (mem_side.mpr hm)

private def mask (p : X → Fin 4) (S : Finset (Fin 4)) : Finset X :=
  Finset.univ.filter fun x => p x ∈ S

private theorem quartet_witness {T U : UnrootedBinaryTree X} {p : X → Fin 4} (a : X)
    (ha : p a = 3) (hp : Function.Surjective p)
    (hT : ∀ S ∈ ({{0}, {1}, {2}, {0, 1}, {0, 1, 2}} : Finset (Finset (Fin 4))),
      mask p S ∈ edgeSplits T)
    (hU : ∀ S ∈ ({{0}, {1}, {1, 2}} : Finset (Finset (Fin 4))), mask p S ∈ edgeSplits U)
    (keep : ∀ C ∈ edgeSplits T, C ≠ mask p {0, 1} → C ≠ (mask p {0, 1})ᶜ → C ∈ edgeSplits U) :
    IsEndReconnection T U p 1 := by
  let old : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {0, 1}, {0, 1, 2}}
  let new : Finset (Finset (Fin 4)) := {{0}, {1}, {1, 2}}
  have oldCluster {S} (h : S ∈ old) : mask p S ∈ clusterSet T a := by
    have ok : ∀ S ∈ old, (3 : Fin 4) ∉ S := by decide
    exact cluster_of_side (hT S h) (by simpa [mask, ha] using ok S h)
  have newCluster {S} (h : S ∈ new) : mask p S ∈ clusterSet U a := by
    have ok : ∀ S ∈ new, (3 : Fin 4) ∉ S := by decide
    exact cluster_of_side (hU S h) (by simpa [mask, ha] using ok S h)
  refine ⟨hp, a, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have ok : ∀ j : Fin 4, j.val + 1 < 4 → {j} ∈ old := by decide
    simpa [mask] using oldCluster (ok i hi)
  · intro j hj h4
    have ok : ∀ k : Fin 4, 0 < k.val → (Finset.univ.filter fun i : Fin 4 => i.val < k.val) ∈ old :=
      by decide
    simpa [mask] using oldCluster (ok ⟨j, h4⟩ hj)
  · intro C hC hc
    have he : C ∈ edgeSplits T := by
      rw [← splitSet_eq_edgeSplits T a]; exact Finset.mem_union_left _ hC
    have hna := notMem_of_mem_clusterSet T a hC
    apply cluster_of_side (keep C he ?_ ?_) hna
    · rintro rfl
      obtain ⟨x₀, h₀⟩ := hp 0
      obtain ⟨x₁, h₁⟩ := hp 1
      obtain ⟨x₂, h₂⟩ := hp 2
      obtain ⟨i, hi | hi⟩ := hc
      · have h₀' := hi x₀ (by simp [mask, h₀])
        have h₁' := hi x₁ (by simp [mask, h₁])
        omega
      · have h₂' := hi x₂ (by simp [mask, h₂])
        have h₃' := hi a (by simp [mask, ha])
        omega
    · rintro rfl
      apply hna
      simp [mask, ha]
  · intro j h4 hj
    have ok : ∀ k : Fin 4, k.val ≠ 1 → (Finset.univ.filter fun i : Fin 4 =>
      min 1 k.val ≤ i.val ∧ i.val < max 1 k.val) ∈ new := by decide
    simpa [mask] using newCluster (ok ⟨j, h4⟩ hj)

private theorem four_arms {T U : UnrootedBinaryTree X} {A B C D : Finset X}
    (hAB : Disjoint A B) (hCD : Disjoint C D) (partition : C ∪ D = (A ∪ B)ᶜ)
    (nA : A.Nonempty) (nB : B.Nonempty) (nC : C.Nonempty) (nD : D.Nonempty)
    (tA : A ∈ edgeSplits T) (tB : B ∈ edgeSplits T) (tC : C ∈ edgeSplits T)
    (tAB : A ∪ B ∈ edgeSplits T) (tD : Dᶜ ∈ edgeSplits T)
    (uA : A ∈ edgeSplits U) (uB : B ∈ edgeSplits U) (uBC : B ∪ C ∈ edgeSplits U)
    (keep : ∀ S ∈ edgeSplits T, S ≠ A ∪ B → S ≠ (A ∪ B)ᶜ → S ∈ edgeSplits U) :
    ∃ p : X → Fin 4, IsEndReconnection T U p 1 := by
  let p (x : X) : Fin 4 := if x ∈ A then 0 else if x ∈ B then 1 else if x ∈ C then 2 else 3
  have lab (x : X) : (p x = 0 ↔ x ∈ A) ∧ (p x = 1 ↔ x ∈ B) ∧
      (p x = 2 ↔ x ∈ C) ∧ (p x = 3 ↔ x ∈ D) := by
    have part : x ∈ C ∨ x ∈ D ↔ ¬(x ∈ A ∨ x ∈ B) := by
      rw [← Finset.mem_union, partition, Finset.mem_compl, Finset.mem_union]
    have h₁ : x ∈ A → x ∉ B := fun hx => Finset.disjoint_left.mp hAB hx
    have h₂ : x ∈ C → x ∉ D := fun hx => Finset.disjoint_left.mp hCD hx
    dsimp [p]
    split_ifs <;> simp_all
  obtain ⟨a, ha⟩ := nD
  have surj : Function.Surjective p := by
    intro i
    have enum : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases enum i with rfl | rfl | rfl | rfl
    · obtain ⟨x, hx⟩ := nA; exact ⟨x, (lab x).1.mpr hx⟩
    · obtain ⟨x, hx⟩ := nB; exact ⟨x, (lab x).2.1.mpr hx⟩
    · obtain ⟨x, hx⟩ := nC; exact ⟨x, (lab x).2.2.1.mpr hx⟩
    · exact ⟨a, (lab a).2.2.2.mpr ha⟩
  have eA : mask p {0} = A := by ext x; simpa [mask] using (lab x).1
  have eB : mask p {1} = B := by ext x; simpa [mask] using (lab x).2.1
  have eC : mask p {2} = C := by ext x; simpa [mask] using (lab x).2.2.1
  have eAB : mask p {0, 1} = A ∪ B := by ext x; simp [mask, (lab x).1, (lab x).2.1]
  have eBC : mask p {1, 2} = B ∪ C := by ext x; simp [mask, (lab x).2.1, (lab x).2.2.1]
  have eD : mask p {0, 1, 2} = Dᶜ := by
    ext x
    have ok : ∀ j : Fin 4, j ∈ ({0, 1, 2} : Finset (Fin 4)) ↔ j ≠ 3 := by decide
    simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, ok, Finset.mem_compl]
    exact (lab x).2.2.2.not
  refine ⟨p, quartet_witness a ((lab a).2.2.2.mpr ha) surj ?_ ?_ ?_⟩
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact eA ▸ tA
    · exact eB ▸ tB
    · exact eC ▸ tC
    · exact eAB ▸ tAB
    · exact eD ▸ tD
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact eA ▸ uA
    · exact eB ▸ uB
    · exact eBC ▸ uBC
  · simpa only [eAB] using keep

omit [DecidableEq X] in
private theorem outside_arm {T : UnrootedBinaryTree X} {u v z : T.V} (huv : T.G.Adj u v)
    (huz : T.G.Adj u z) (hz : z ≠ v) : edgeSide T u z ⊆ edgeSide T v u := by
  classical
  rw [← compl_edgeSide T huv]
  exact fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp (arms_disjoint huz huv hz) hx)

/-- **A graph nearest-neighbour interchange has a four-block split presentation.**
Let `T,U` be unrooted binary trees on the same finite taxon set.
Assume `IsNNIStep T U`: at an edge with two internal ends, one pendant branch on each side is
exchanged, with a leaf-label-preserving graph isomorphism to `U`.
Then the taxa map onto four blocks giving `IsEndReconnection T U p 1`.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, J. Comput. Biol. 22 (2015),
§2.2, Fig. 1, https://doi.org/10.1089/cmb.2015.0146. -/
theorem exists_endReconnection_of_isNNIStep {T U : UnrootedBinaryTree X} (h : IsNNIStep T U) :
    ∃ p : X → Fin 4, IsEndReconnection T U p 1 := by
  classical
  obtain ⟨u, v, b, c, huv, hu, hv, hub, hbv, hvc, hcu, φ, hlab⟩ := h
  obtain ⟨d, hdv, hdb, hud, hnu⟩ := third_arm hu huv hub hbv
  obtain ⟨e, heu, hec, hve, hnv⟩ := third_arm hv huv.symm hvc hcu
  let A := edgeSide T u b
  let B := edgeSide T u d
  let C := edgeSide T v c
  let D := edgeSide T v e
  have ab : A ∪ B = edgeSide T v u := central_union hu huv hub hud hbv hdv hnu
  have cd : C ∪ D = edgeSide T u v := central_union hv huv.symm hvc hve hcu heu hnv
  have partition : C ∪ D = (A ∪ B)ᶜ := by rw [ab, cd, compl_edgeSide T huv.symm]
  have keepSide := fun {o i : T.V} (hoi : T.G.Adj o i) (hne : s(u, v) ≠ s(o, i)) =>
    moved_side huv hub hbv hvc hcu φ hlab hoi hne
  have hbu := hub.ne.symm
  have hcv := hvc.ne.symm
  have hdu := hud.ne.symm
  have hev := hve.ne.symm
  have huv' := huv.ne
  have hvu' := huv.ne.symm
  have mA : U.G.Adj (φ v) (φ b) ∧ A = edgeSide U (φ v) (φ b) := by
    simpa [A, relocate, hbu, hbv] using keepSide hub (by grind [Sym2.eq_iff])
  have mB : U.G.Adj (φ u) (φ d) ∧ B = edgeSide U (φ u) (φ d) := by
    simpa [B, relocate, hdb, hdu, hdv, huv'] using keepSide hud (by grind [Sym2.eq_iff])
  have mC : U.G.Adj (φ u) (φ c) ∧ C = edgeSide U (φ u) (φ c) := by
    simpa [C, relocate, hvu', hcu, hcv] using keepSide hvc (by grind [Sym2.eq_iff])
  have mD : U.G.Adj (φ v) (φ e) ∧ D = edgeSide U (φ v) (φ e) := by
    simpa [D, relocate, hev, heu, hec, hvu'] using keepSide hve (by grind [Sym2.eq_iff])
  have mid : U.G.Adj (φ u) (φ v) := by
    apply φ.map_rel_iff.mpr
    apply (swapped_darts hub hbv hvc hcu).mpr
    exact ⟨u, v, huv, by simp [relocate, Ne.symm hbv, huv'],
      by simp [relocate, hvu', Ne.symm hcu]⟩
  have bc : B ∪ C = edgeSide U (φ v) (φ u) := by
    have bL := outside_arm mid mB.1 (φ.injective.ne hdv)
    have cL := outside_arm mid mC.1 (φ.injective.ne hcv)
    have aR := outside_arm mid.symm mA.1 (φ.injective.ne hbu)
    have dR := outside_arm mid.symm mD.1 (φ.injective.ne heu)
    rw [← mB.2] at bL; rw [← mC.2] at cL; rw [← mA.2] at aR; rw [← mD.2] at dR
    apply Finset.Subset.antisymm (Finset.union_subset bL cL)
    intro x hx
    have hr : x ∉ edgeSide U (φ u) (φ v) := Finset.mem_compl.mp (compl_edgeSide U mid ▸ hx)
    have pc : x ∈ C ∨ x ∈ D ↔ ¬(x ∈ A ∨ x ∈ B) := by
      rw [← Finset.mem_union, partition, Finset.mem_compl, Finset.mem_union]
    rw [Finset.mem_union]
    have na : x ∉ A := fun h => hr (aR h)
    have nd : x ∉ D := fun h => hr (dR h)
    tauto
  let _ : Nontrivial T.V := ⟨⟨u, v, huv.ne⟩⟩
  obtain ⟨w, hw⟩ := T.isTree.exists_vert_degree_one_of_nontrivial
  let a := T.label.symm ⟨w, hw⟩
  apply four_arms (A := A) (B := B) (C := C) (D := D)
    (arms_disjoint hub hud hdb.symm) (arms_disjoint hvc hve hec.symm) partition
    (side_nonempty a hub) (side_nonempty a hud) (side_nonempty a hvc) (side_nonempty a hve)
    (side_mem hub) (side_mem hud) (side_mem hvc) (ab ▸ side_mem huv.symm)
    (by rw [show Dᶜ = edgeSide T e v from compl_edgeSide T hve]; exact side_mem hve.symm)
    (mA.2 ▸ side_mem mA.1) (mB.2 ▸ side_mem mB.1) (bc ▸ side_mem mid.symm)
  intro S hs h₁ h₂
  obtain ⟨⟨o, i⟩, hi, rfl⟩ := Finset.mem_image.mp hs
  have hoi : T.G.Adj o i := (Finset.mem_filter.mp hi).2
  have hn : s(u, v) ≠ s(o, i) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨ho, hi⟩ | ⟨hi, ho⟩ <;> subst o <;> subst i
    · exact h₂ (by rw [ab, compl_edgeSide T huv.symm])
    · exact h₁ ab.symm
  obtain ⟨ha, he⟩ := keepSide hoi hn
  exact he ▸ side_mem ha

/-- **A graph nearest-neighbour interchange has Robinson–Foulds distance two.**
Let `T,U` be unrooted binary trees on the same finite taxon set, and let `a` be any taxon.
Assume `IsNNIStep T U`: the two subtrees exchanged across an internal edge are reattached at
opposite ends, up to a leaf-label-preserving graph isomorphism. Then `rfDist a T U = 2`.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, J. Comput. Biol. 22 (2015),
§2.2, Fig. 1, https://doi.org/10.1089/cmb.2015.0146. -/
theorem rfDist_of_isNNIStep {T U : UnrootedBinaryTree X} (h : IsNNIStep T U) (a : X) :
    rfDist a T U = 2 := by
  obtain ⟨p, hp⟩ := exists_endReconnection_of_isNNIStep h
  exact rfDist_nni hp a

end GraphNNI

end Biology.Phylogenetics.PathRearrangement
