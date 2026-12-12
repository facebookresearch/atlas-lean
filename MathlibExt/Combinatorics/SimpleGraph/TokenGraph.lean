/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.PowersetCard
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Token slides and the components of a token graph

A configuration records occupied vertices, not identities of tokens. One edge changes a
single occupied vertex, leaving all other positions unchanged. Connectivity in the base
graph controls exactly which such redistributions are possible.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- **The graph of legal slides of indistinguishable tokens.** A vertex is a finite set of
exactly `k` occupied base vertices. Two configurations are adjacent when one token moves
along a base edge to a vacant vertex; all other tokens stay put. The definition also
allows zero tokens and a fully occupied finite graph.

Source: Fabila-Monroy et al., [§§1–2, pp. 1–3](https://arxiv.org/pdf/0910.4774v1#page=3),
for the token graph and its neighborhood formula. The two boundary cases are included here. -/
def tokenGraph (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Set.powersetCard V k) where
  Adj S T := ∃ a b : V, ∃ R : Finset V, G.Adj a b ∧ a ∉ R ∧ b ∉ R ∧
    S.val = insert a R ∧ T.val = insert b R
  symm := ⟨by
    rintro S T ⟨a, b, R, hab, ha, hb, hs, ht⟩
    exact ⟨b, a, R, hab.symm, hb, ha, ht, hs⟩⟩
  loopless := ⟨by
    rintro S ⟨a, b, R, hab, ha, _, hs, ht⟩
    have h : a ∈ insert b R := by rw [← ht, hs]; exact Finset.mem_insert_self a R
    exact (Finset.mem_insert.mp h).elim hab.ne ha⟩

/-- **One token slide.** Adjacency means that deleting an occupied vertex and inserting a
previously unoccupied neighbor gives exactly the target configuration.

Source: Fabila-Monroy et al., [§2, p. 3](https://arxiv.org/pdf/0910.4774v1#page=3),
for the neighborhood description. -/
theorem tokenGraph_adj_iff {G : SimpleGraph V} {k : ℕ} {S T : Set.powersetCard V k} :
    (G.tokenGraph k).Adj S T ↔ ∃ a ∈ S.val, ∃ b ∉ S.val,
      G.Adj a b ∧ T.val = insert b (S.val.erase a) := by
  constructor
  · rintro ⟨a, b, R, hab, ha, hb, hs, ht⟩
    refine ⟨a, hs ▸ Finset.mem_insert_self _ _, b, ?_, hab, ?_⟩
    · simp [hs, hab.ne.symm, hb]
    · simp [hs, ht, Finset.erase_insert ha]
  · rintro ⟨a, ha, b, hb, hab, ht⟩
    exact ⟨a, b, S.val.erase a, hab, Finset.notMem_erase _ _,
      fun h => hb (Finset.mem_of_mem_erase h), (Finset.insert_erase ha).symm, ht⟩

/-- **Tokens in a connected component.** Count the occupied vertices whose base-graph
component is the specified one. Token identities play no role.

Source: Fabila-Monroy et al., [§1, pp. 1–2](https://arxiv.org/pdf/0910.4774v1#page=1),
for configurations as sets of occupied vertices. The component count is defined here. -/
noncomputable def componentTokenCount (G : SimpleGraph V) (S : Finset V)
    (C : G.ConnectedComponent) : ℕ := by
  classical exact (S.filter fun v => G.connectedComponentMk v = C).card

private theorem slide_count {G : SimpleGraph V} {k : ℕ} {S T : Set.powersetCard V k}
    (h : (G.tokenGraph k).Adj S T) (C : G.ConnectedComponent) :
    G.componentTokenCount S.val C = G.componentTokenCount T.val C := by
  classical
  obtain ⟨a, b, R, hab, ha, hb, hs, ht⟩ := h
  have eq : G.connectedComponentMk a = G.connectedComponentMk b :=
    ConnectedComponent.sound hab.reachable
  by_cases hc : G.connectedComponentMk b = C <;>
    simp [componentTokenCount, hs, ht, Finset.filter_insert, eq, hc, ha, hb]

private def swapped (a b : V) {k : ℕ} (S : Set.powersetCard V k) :
    Set.powersetCard V k := Set.powersetCard.map k (Equiv.swap a b).toEmbedding S

private theorem mem_swap {k : ℕ} (a b z : V) (S : Set.powersetCard V k) :
    z ∈ (swapped a b S).val ↔ Equiv.swap a b z ∈ S.val := by
  simp [swapped, Finset.mem_map_equiv]

private theorem reachable_swap_edge {G : SimpleGraph V} {a b : V} (h : G.Adj a b) {k : ℕ}
    (S : Set.powersetCard V k) : (G.tokenGraph k).Reachable S (swapped a b S) := by
  by_cases ha : a ∈ S.val <;> by_cases hb : b ∈ S.val
  · have eq : swapped a b S = S := by
      apply Subtype.ext; ext z
      rw [mem_swap]; by_cases hza : z = a <;> by_cases hzb : z = b <;>
        simp_all [Equiv.swap_apply_def]
    rw [eq]
  · apply Adj.reachable; apply tokenGraph_adj_iff.mpr
    refine ⟨a, ha, b, hb, h, ?_⟩
    ext z; rw [mem_swap]; by_cases hza : z = a <;> by_cases hzb : z = b <;>
      simp_all [Equiv.swap_apply_def]
  · apply Adj.reachable; apply tokenGraph_adj_iff.mpr
    refine ⟨b, hb, a, ha, h.symm, ?_⟩
    ext z; rw [mem_swap]; by_cases hza : z = a <;> by_cases hzb : z = b <;>
      simp_all [Equiv.swap_apply_def]
  · have eq : swapped a b S = S := by
      apply Subtype.ext; ext z
      rw [mem_swap]; by_cases hza : z = a <;> by_cases hzb : z = b <;>
        simp_all [Equiv.swap_apply_def]
    rw [eq]

-- The realizable permutations form a submonoid. Along a base walk the transpositions
-- on consecutive edges generate the exchange of its two endpoints.
private theorem transport {G : SimpleGraph V} {k : ℕ} {x y : V} (hxy : G.Reachable x y) :
    ∀ s : Set.powersetCard V k, (G.tokenGraph k).Reachable s (swapped x y s) := by
  let act (p : Equiv.Perm V) (s : Set.powersetCard V k) := Set.powersetCard.map k p.toEmbedding s
  let M : Submonoid (Equiv.Perm V) :=
    { carrier := {p | ∀ s, (G.tokenGraph k).Reachable s (act p s)}
      one_mem' := fun s => by
        have heq : act 1 s = s := Subtype.ext (Finset.map_refl ..)
        exact heq.symm ▸ Reachable.refl (G := G.tokenGraph k) s
      mul_mem' := fun {p q} hp hq s => by
        have heq : act p (act q s) = act (p * q) s := Subtype.ext (Finset.map_map ..)
        exact heq ▸ (hq s).trans (hp (act q s)) }
  change Equiv.swap x y ∈ M
  rw [G.reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => rw [Equiv.swap_self]; exact M.one_mem
  | tail _ hab ih => exact SubmonoidClass.swap_mem_trans M ih (reachable_swap_edge hab)

section Alignment

variable {V C : Type*} [DecidableEq V] [DecidableEq C] {k : ℕ}

omit [DecidableEq V] in
private theorem exists_partner_of_card_filter_eq (classOf : V → C) {s t : Finset V} {x : V}
    (h : (s.filter fun v ↦ classOf v = classOf x).card =
      (t.filter fun v ↦ classOf v = classOf x).card) (hx : x ∈ s) (hxt : x ∉ t) :
    ∃ y ∈ t, y ∉ s ∧ classOf x = classOf y := by
  have hns : ¬ t.filter (fun v ↦ classOf v = classOf x) ⊆
      s.filter (fun v ↦ classOf v = classOf x) := by
    intro hsub
    have heq := Finset.eq_of_subset_of_card_le hsub h.le
    have hmem : x ∈ s.filter (fun v ↦ classOf v = classOf x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
    rw [← heq] at hmem
    exact hxt (Finset.mem_filter.mp hmem).1
  obtain ⟨y, hyt, hys⟩ := Finset.not_subset.mp hns
  obtain ⟨hyt, hyc⟩ := Finset.mem_filter.mp hyt
  exact ⟨y, hyt, fun hy ↦ hys (Finset.mem_filter.mpr ⟨hy, hyc⟩), hyc.symm⟩

private theorem sdiff_map_swap (s t : Finset V) {x y : V} (hys : y ∉ s) (hyt : y ∈ t) :
    s.map (Equiv.swap x y).toEmbedding \ t = (s \ t).erase x := by
  ext z
  by_cases hzx : z = x
  · subst z
    simp [Finset.mem_map_equiv, hys]
  by_cases hzy : z = y
  · subst z
    simp [hyt]
  simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hzx hzy, hzx]

/-- If swapping any two vertices of the same class gives a reachable configuration, then
configurations with equal counts in each class are reachable from one another. -/
private theorem alignConfig (classOf : V → C)
    (H : SimpleGraph (Set.powersetCard V k))
    (hswap : ∀ x y, classOf x = classOf y → ∀ s, H.Reachable s
      ⟨s.val.map (Equiv.swap x y).toEmbedding, (Finset.card_map _).trans s.property⟩)
    (S T : Set.powersetCard V k)
    (hcount : ∀ c, (S.val.filter fun v ↦ classOf v = c).card =
      (T.val.filter fun v ↦ classOf v = c).card) : H.Reachable S T := by
  by_cases hsub : S.val ⊆ T.val
  · have heq : S = T := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by simp))
    exact heq ▸ Reachable.refl _
  obtain ⟨x, hx, hxt⟩ := Finset.not_subset.mp hsub
  obtain ⟨y, hyt, hys, hxy⟩ := exists_partner_of_card_filter_eq classOf (hcount (classOf x)) hx hxt
  let U : Set.powersetCard V k :=
    ⟨S.val.map (Equiv.swap x y).toEmbedding, (Finset.card_map _).trans S.property⟩
  have hU : ∀ c, (U.val.filter fun v ↦ classOf v = c).card =
      (T.val.filter fun v ↦ classOf v = c).card := by
    intro c
    refine Eq.trans ?_ (hcount c)
    dsimp only [U]
    rw [Finset.filter_map, Finset.card_map]
    apply congrArg Finset.card
    exact Finset.filter_congr fun z _ ↦ by simp [Equiv.apply_swap_eq_self hxy]
  exact (hswap x y hxy S).trans (alignConfig classOf H hswap U T hU)
termination_by (S.val \ T.val).card
decreasing_by
  rw [sdiff_map_swap _ _ hys hyt]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hx, hxt⟩)

end Alignment

/-- **Reachability in a token graph is equality of the component counts.** Two finite
configurations of the same size can be joined by legal slides exactly when each connected
component of the base graph contains the same number of tokens in both configurations.

Source: Fabila-Monroy et al., [§3, Theorem 1 and its proof, p. 4](https://arxiv.org/pdf/0910.4774v1#page=4),
for connectedness over a connected base and moving tokens along a path. The equivalence
for arbitrary components, including empty or fully occupied ones, is proved here. -/
theorem tokenGraph_reachable_iff {G : SimpleGraph V} {k : ℕ} (S T : Set.powersetCard V k) :
    (G.tokenGraph k).Reachable S T ↔
      ∀ C : G.ConnectedComponent,
        G.componentTokenCount S.val C = G.componentTokenCount T.val C := by
  classical
  constructor
  · rintro ⟨p⟩ C
    induction p with
    | nil => rfl
    | cons h _ ih => exact (slide_count h C).trans ih
  · intro equal
    apply alignConfig G.connectedComponentMk (G.tokenGraph k) _ S T
    · exact equal
    · exact fun _ _ e => transport (ConnectedComponent.exact e)

/-- **A connected graph has connected token graphs throughout its feasible range.** If the
base is a finite connected graph and `k` is at most its number of vertices, the graph of
`k` tokens is connected. The zero-token and full configurations are allowed.

Source: Fabila-Monroy et al., [§3, Theorem 1, p. 4](https://arxiv.org/pdf/0910.4774v1#page=4),
for the connected, nontrivial token graph. The endpoint cases are included here. -/
theorem Connected.tokenGraph [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    (hk : k ≤ Fintype.card V) : (G.tokenGraph k).Connected := by
  classical
  let _ : Nonempty (Set.powersetCard V k) := Set.powersetCard.nonempty_iff.mpr hk
  constructor
  intro S T
  apply (tokenGraph_reachable_iff S T).mpr
  intro C
  have hc (v : V) : G.connectedComponentMk v = C := by
    induction C using ConnectedComponent.ind with
    | _ w => exact ConnectedComponent.sound (hG.preconnected v w)
  simp [componentTokenCount, hc]

private theorem only_config_connected {G : SimpleGraph V} {k : ℕ}
    (ex : Nonempty (Set.powersetCard V k))
    (uniq : ∀ S T : Set.powersetCard V k, S = T) : (G.tokenGraph k).Connected := by
  let _ := ex
  constructor
  intro S T; rw [uniq S T]

/-- **Connectivity of the token graph on a finite base.** The token graph is connected
exactly when configurations exist and either the base is connected, no tokens are present,
or every vertex is occupied. In the two extreme cases there is just one configuration,
regardless of how many components the base has.

Source: Fabila-Monroy et al., [§§2–3, pp. 3–4](https://arxiv.org/pdf/0910.4774v1#page=4),
for connectedness over a connected base in the range `1 ≤ k < n`. The converse, empty
configuration space and singleton configuration spaces are derived here. -/
theorem tokenGraph_connected_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (G.tokenGraph k).Connected ↔
      k ≤ Fintype.card V ∧ (k = 0 ∨ k = Fintype.card V ∨ G.Connected) := by
  classical
  constructor
  · intro h
    obtain ⟨S⟩ := h.nonempty
    have le := S.property ▸ Finset.card_le_univ S.val
    refine ⟨le, ?_⟩
    by_cases hz : k = 0
    · exact Or.inl hz
    by_cases hf : k = Fintype.card V
    · exact Or.inr (Or.inl hf)
    refine Or.inr (Or.inr ?_)
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    constructor
    intro a b
    by_cases hab : a = b
    · rw [hab]
    let rest := ((Finset.univ : Finset V).erase a).erase b
    have count : rest.card = Fintype.card V - 2 := by
      have hb : b ∈ (Finset.univ : Finset V).erase a := Finset.mem_erase.mpr
        ⟨Ne.symm hab, Finset.mem_univ b⟩
      dsimp only [rest]
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ]; omega
    obtain ⟨R, sub, size⟩ := Finset.exists_subset_card_eq
      (show k - 1 ≤ rest.card by omega)
    have ha : a ∉ R := fun ha => (Finset.notMem_erase a _) (Finset.mem_of_mem_erase (sub ha))
    have hb : b ∉ R := fun hb => (Finset.notMem_erase b _) (sub hb)
    let A : Set.powersetCard V k := ⟨insert a R, by
      rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem ha, size]; omega⟩
    let B : Set.powersetCard V k := ⟨insert b R, by
      rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hb, size]; omega⟩
    have c := (tokenGraph_reachable_iff A B).mp (h.preconnected A B) (G.connectedComponentMk a)
    apply ConnectedComponent.exact
    by_contra no
    have nr : ¬ G.Reachable b a := fun r => no (ConnectedComponent.sound r.symm)
    simp [A, B, componentTokenCount, Finset.filter_insert, nr, ha] at c
  · rintro ⟨hk, hz | hf | hG⟩
    · apply only_config_connected (Set.powersetCard.nonempty_iff.mpr hk)
      intro S T; apply Subtype.ext
      exact (Finset.card_eq_zero.mp (S.property.trans hz)).trans
        (Finset.card_eq_zero.mp (T.property.trans hz)).symm
    · apply only_config_connected (Set.powersetCard.nonempty_iff.mpr hk)
      intro S T; apply Subtype.ext
      exact (Finset.eq_univ_of_card _ (S.property.trans hf)).trans
        (Finset.eq_univ_of_card _ (T.property.trans hf)).symm
    · exact hG.tokenGraph hk

end SimpleGraph
