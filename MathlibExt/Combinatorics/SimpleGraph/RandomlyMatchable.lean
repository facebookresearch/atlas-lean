/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Set

/-!
# Randomly matchable graphs

Perfect extension here is required for every partial matching, including the empty one.
A fixed perfect matching supplies partners. Replacing edges on two or three partner pairs
forces the remaining endpoints to be adjacent. Those local implications determine the graph.
-/
namespace SimpleGraph.RandomMatching
variable {V : Type*} {G : SimpleGraph V}

/-- **Random matchability.** Every matching subgraph is contained in some perfect matching
of the original graph. The completion must preserve every edge already selected.

Source: Deniz and Ekim, [*Critical Equimatchable Graphs*, §2, p. 3](https://arxiv.org/pdf/2202.07929v1#page=3). -/
@[expose] public def Extends (G : SimpleGraph V) : Prop := ∀ M : G.Subgraph, M.IsMatching → ∃ P :
    G.Subgraph, P.IsPerfectMatching ∧ M ≤ P

/-- **Perfect extension versus maximal matchings.** On a finite graph, perfect extension
of every partial matching is equivalent to perfection of every inclusion-maximal matching.
Maximal does not mean maximum-cardinality here.

Source: Deniz and Ekim, [§2, p. 3](https://arxiv.org/pdf/2202.07929v1#page=3), randomly matchable and equimatchable graphs. -/
public theorem extends_iff [Finite V] : Extends G ↔ ∀ M :
    G.Subgraph, Maximal Subgraph.IsMatching M → M.IsPerfectMatching := by
  constructor
  · intro all M max; obtain ⟨P, h, inc⟩ := all M max.1; exact max.eq_of_le h.1 inc ▸ h
  · intro all M hm
    obtain ⟨P, inc, h⟩ := exists_maximal_ge_of_wellFoundedGT Subgraph.IsMatching M hm
    exact ⟨P, all P h, inc⟩

private lemma exists_perfect (all : Extends G) : ∃ P : G.Subgraph, P.IsPerfectMatching := by
  obtain ⟨P, h, _⟩ := all ⊥ (fun _ hv => (Set.notMem_empty _ hv).elim); exact ⟨P, h⟩

private noncomputable def mate {P : G.Subgraph} (p : P.IsPerfectMatching) (x : V) :=
    (Subgraph.isPerfectMatching_iff.mp p x).choose

private lemma matched {P : G.Subgraph} (p : P.IsPerfectMatching) (x : V) : P.Adj x (mate p x) :=
    (Subgraph.isPerfectMatching_iff.mp p x).choose_spec.1

private lemma invol {P : G.Subgraph} (p : P.IsPerfectMatching) (x : V) : mate p (mate p x) = x :=
    p.1.eq_of_adj_left (matched p _) (matched p x).symm

private lemma missed {M P : G.Subgraph} (hm : M.IsMatching) (hp : P.IsMatching) (sub : M ≤ P)
    {x y : V} (hx : x ∉ M.verts) (xy : P.Adj x y) : y ∉ M.verts := by
  intro hy
  obtain ⟨z, yz, _⟩ := hm hy
  have zx := hp.eq_of_adj_left (sub.2 yz) xy.symm; exact hx (zx ▸ yz.snd_mem)

/-- **Maximality by uncovered vertices.** A matching is maximal exactly when there is no
edge between two uncovered vertices. This is an inclusion test on actual matching edges.

Source: derived here, for the matchings of Deniz and Ekim, [§2, p. 3](https://arxiv.org/pdf/2202.07929v1#page=3). -/
public theorem maximal_iff_no_free_edge {M : G.Subgraph} (hm : M.IsMatching) :
    Maximal Subgraph.IsMatching M ↔ ∀ ⦃x y⦄, x ∉ M.verts → y ∉ M.verts → ¬G.Adj x y := by
  constructor
  · intro max x y hx hy xy; let E := G.subgraphOfAdj xy; have he : E.IsMatching := .subgraphOfAdj xy
    have dis : Disjoint M.support E.support := by
      rw [hm.support_eq_verts, he.support_eq_verts]; apply Set.disjoint_left.mpr; intro w hw hit
      change w ∈ ({x, y} : Set V) at hit
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hit
      rcases hit with rfl | rfl
      · exact hx hw
      · exact hy hw
    have inc := max.2 (hm.sup he dis) (le_sup_left : M ≤ M ⊔ E)
    exact hx (inc.1 (Or.inr (by simp [E, subgraphOfAdj_verts])))
  · intro no; refine ⟨hm, ?_⟩; intro P hp sub
    have verts : P.verts ⊆ M.verts := by
      intro x hx
      by_contra miss
      obtain ⟨y, xy, _⟩ := hp hx; exact no miss (missed hm hp sub miss xy) (P.adj_sub xy)
    refine ⟨verts, ?_⟩
    intro x y xy
    obtain ⟨z, xz, _⟩ := hm (verts xy.fst_mem); exact hp.eq_of_adj_left (sub.2 xz) xy ▸ xz

-- Keep the old matching exactly on pairs neither of whose vertices the patch meets.

private def rest {P : G.Subgraph} (p : P.IsPerfectMatching) (S : Set V) : G.Subgraph where
  verts := {x | x ∉ S ∧ mate p x ∉ S}
  Adj x y := (x ∉ S ∧ mate p x ∉ S) ∧ mate p x = y
  adj_sub := fun {x _} h => h.2 ▸ P.adj_sub (matched p x)
  edge_vert := And.left
  symm := ⟨by rintro x y ⟨⟨a, b⟩, rfl⟩; exact ⟨⟨b, by rwa [invol]⟩, invol p x⟩⟩

private lemma rest_matching {P : G.Subgraph} (p : P.IsPerfectMatching) (S : Set V) :
    (rest p S).IsMatching := fun x hx => ⟨mate p x, ⟨hx, rfl⟩, fun _ h => h.2.symm⟩

private lemma force {P N : G.Subgraph} (all : Extends G) (p : P.IsPerfectMatching) (hN :
    N.IsMatching) {x y : V} (free : x ∉ N.verts) (old : mate p x ∈ N.verts) (only : ∀ z,
      z ∉ N.verts → mate p z ∈ N.verts → z = x ∨ z = y) : G.Adj x y := by
  classical
  let K := rest p N.verts
  have hk := rest_matching p N.verts
  have dis : Disjoint K.support N.support := by
    rw [hk.support_eq_verts, hN.support_eq_verts]; exact Set.disjoint_left.mpr (fun _ h => h.1)
  -- Extending the patch together with all untouched pairs forces the two holes to pair.
  have hM := hk.sup hN dis; obtain ⟨Q, hq, sub⟩ := all (K ⊔ N) hM
  have hx : x ∉ (K ⊔ N).verts := fun h => h.elim (fun a => a.2 old) free
  obtain ⟨z, xz, _⟩ := Subgraph.isPerfectMatching_iff.mp hq x
  have miss := missed hM hq.1 sub hx xz; have hn : z ∉ N.verts := fun h => miss (Or.inr h)
  have hm : mate p z ∈ N.verts := by by_contra a; exact miss (Or.inl ⟨hn, a⟩)
  exact ((only z hn hm).resolve_left (Q.adj_sub xz).ne.symm) ▸ Q.adj_sub xz

private lemma mirror {P : G.Subgraph} (all : Extends G) (p : P.IsPerfectMatching) {x y : V} (xy :
    G.Adj x y) : G.Adj (mate p x) (mate p y) := by
  have nx := (P.adj_sub (matched p x)).ne
  by_cases pair : mate p x = y
  · subst y; rw [invol]; exact xy.symm
  apply force (N := G.subgraphOfAdj xy) all p (.subgraphOfAdj xy)
  · simp [subgraphOfAdj_verts, nx.symm, pair]
  · simp [subgraphOfAdj_verts, invol]
  · intro z _ hz
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h
    · exact Or.inl ((invol p z).symm.trans (congrArg (mate p) h))
    · exact Or.inr ((invol p z).symm.trans (congrArg (mate p) h))

-- Read adjacency after exchanging the second endpoint with its partner.

private def Cross {P : G.Subgraph} (p : P.IsPerfectMatching) (x y : V) : Prop := G.Adj x (mate p y)

private lemma reflCross {P : G.Subgraph} (p : P.IsPerfectMatching) (x : V) : Cross p x x :=
    P.adj_sub (matched p x)

private lemma symCross {P : G.Subgraph} (all : Extends G) (p : P.IsPerfectMatching) {x y : V}
    (xy : Cross p x y) : Cross p y x := by
  simpa only [Cross, invol p] using (mirror all p xy).symm

private lemma flipCross {P : G.Subgraph} (all : Extends G) (p : P.IsPerfectMatching) (x y : V) :
    Cross p (mate p x) (mate p y) ↔ Cross p x y := by
  constructor <;> intro h <;> simpa only [Cross, invol p] using mirror all p h

private lemma composeCross {P : G.Subgraph} (all : Extends G) (p : P.IsPerfectMatching) {x y z :
    V} (xy : Cross p x y) (yz : Cross p y z) (distinct : z ≠ mate p x) : Cross p x z := by
  classical
  by_cases eq : x = y
  · exact eq ▸ yz
  by_cases eq' : y = z
  · exact eq' ▸ xy
  by_cases eq'' : x = z
  · exact eq'' ▸ reflCross p x
  let m := mate p; have inv (w) : m (m w) = w := invol p w
  have fix (w) : m w ≠ w := (P.adj_sub (matched p w)).ne.symm
  have left : G.Adj (m x) y := (symCross all p xy).symm
  have right : G.Adj (m y) z := (symCross all p yz).symm
  -- Use the two cross edges and keep every original pair outside these six vertices.
  let A := G.subgraphOfAdj left; let B := G.subgraphOfAdj right
  have hA : A.IsMatching := .subgraphOfAdj left; have hB : B.IsMatching := .subgraphOfAdj right
  have dis : Disjoint A.support B.support := by
    rw [hA.support_eq_verts, hB.support_eq_verts]
    apply Set.disjoint_left.mpr
    intro v hv hw; change v ∈ ({m x, y} : Set V) at hv; change v ∈ ({m y, z} : Set V) at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw; grind
  have mem (v) : v ∈ (A ⊔ B).verts ↔ v = m x ∨ v = y ∨ v = m y ∨ v = z := by
    simp [A, B, Subgraph.verts_sup, subgraphOfAdj_verts]; tauto
  apply force (N := A ⊔ B) all p (hA.sup hB dis)
  · rw [mem]; have ne := G.ne_of_adj xy; change x ≠ m y at ne; grind
  · rw [mem]; exact Or.inl rfl
  · intro v no hit
    rw [mem] at no hit
    change m v = m x ∨ m v = y ∨ m v = m y ∨ m v = z at hit; change v = x ∨ v = m z; grind

private def near {P : G.Subgraph} (p : P.IsPerfectMatching) (x y : V) : Prop :=
    Cross p x y ∨ Cross p x (mate p y)

private lemma flipNear {P : G.Subgraph} (p : P.IsPerfectMatching) (x y : V) : near p x
    (mate p y) ↔ near p x y := by
  simp only [near, invol, or_comm]

private lemma allNear {P : G.Subgraph} (all : Extends G) (p : P.IsPerfectMatching) (conn :
    G.Connected) (a b : V) : near p a b := by
  have chain {x y z : V} (h : Cross p x y) (k : Cross p y z) : near p x z := by
    by_cases eq : z = mate p x
    · exact Or.inr (by rw [eq, invol]; exact reflCross p x)
    · exact Or.inl (composeCross all p h k eq)
  obtain ⟨walk⟩ := conn a b; induction walk with
  | nil => exact Or.inl (reflCross p _)
  | @cons x y z edge _ ih =>
    have first : Cross p x (mate p y) := by simpa only [Cross, invol] using edge
    rcases ih with r | r
    · exact (flipNear p x z).mp (chain first ((flipCross all p y z).mpr r))
    · exact chain first (by simpa only [invol] using (flipCross all p y (mate p z)).mpr r)

/-- **Balanced complete bipartite structure on the original labels.** One vertex set and
its complement have the same cardinality. The edges are precisely the pairs crossing
between those sets; no edges within a part are permitted.

Source: labeled form of the balanced bipartite case in Deniz and Ekim, [Lemma 2.9, p. 4](https://arxiv.org/pdf/2202.07929v1#page=4). -/
@[expose] public def Balanced (G : SimpleGraph V) : Prop := ∃ L : Set V, Nonempty (L ≃ (Lᶜ :
    Set V)) ∧ ∀ x y, G.Adj x y ↔ (x ∈ L ∧ y ∉ L) ∨ (x ∉ L ∧ y ∈ L)

private lemma bij_size [Finite V] {S T : Set V} : Nonempty (S ≃ T) ↔ S.ncard = T.ncard := by
  classical
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite T
  exact ⟨fun h => Nat.card_congr h.some, fun h => ⟨Fintype.equivOfCardEq
    (by simpa only [Set.fintypeCard_eq_ncard] using h)⟩⟩

private lemma dichotomy (all : Extends G) (conn : G.Connected) {P : G.Subgraph} (p :
    P.IsPerfectMatching) : G = ⊤ ∨ Balanced G := by
  classical
  let m := mate p
  have inv (v) : m (m v) = v := invol p v
  have inj : Function.Injective m := Function.LeftInverse.injective inv
  -- If both cross orientations occur, completeness propagates. Otherwise the
  -- relation on oriented pairs is transitive and the root divides the two sides.
  by_cases amb : ∃ a b, Cross p a b ∧ Cross p a (m b)
  · obtain ⟨a, b, ab, ab'⟩ := amb
    have center (v : V) (h : v ≠ m a) : Cross p a v := by
      rcases allNear all p conn b v with bv | bv
      · exact composeCross all p ab bv h
      · exact composeCross all p ab' (by simpa only [invol] using
          (flipCross all p b (mate p v)).mpr bv) h
    have second (v : V) (h : v ≠ a) : Cross p (m a) v := by
      have c := center (m v) (fun eq => h (inj eq))
      simpa only [invol, m] using (flipCross all p a (m v)).mpr c
    have saturate (x z : V) (ne : z ≠ m x) : Cross p x z := by
      by_cases hx : x = m a
      · subst x; rw [inv] at ne; exact second _ ne
      by_cases hz : z = m a
      · subst z; exact symCross all p (second _ (fun eq => ne (congrArg m eq.symm)))
      exact composeCross all p (symCross all p (center x hx)) (center z hz) ne
    left; ext x y; constructor
    · exact fun e => e.ne
    · intro ne
      have h := saturate x (m y) (fun eq => ne (inj eq).symm); simpa only [Cross, m, invol] using h
  · right; obtain ⟨a⟩ := conn.nonempty
    have trans {x y z : V} (xy : Cross p x y) (yz : Cross p y z) : Cross p x z :=
      composeCross all p xy yz (by rintro rfl; exact amb ⟨y, x, symCross all p xy, yz⟩)
    let L := {x | Cross p a x}; have flip (x : V) : m x ∈ L ↔ x ∉ L := by
      refine ⟨fun h k => amb ⟨a, x, k, h⟩, fun no => (allNear all p conn a x).resolve_left no⟩
    have equiv (x y : V) : Cross p x y ↔ (x ∈ L ↔ y ∈ L) := by
      refine ⟨fun h => ⟨fun hx => trans hx h, fun hy => trans hy (symCross all p h)⟩, ?_⟩
      intro iff; by_cases hx : x ∈ L
      · exact trans (symCross all p hx) (iff.mp hx)
      · exact (flipCross all p x y).mp (trans (symCross all p ((flip x).mpr hx)) ((flip y).mpr
          (mt iff.mpr hx)))
    refine ⟨L, ?_, ?_⟩
    · refine ⟨{ toFun := fun x => ⟨m x, fun h => (flip _).mp h x.property⟩,
                invFun := fun y => ⟨m y, (flip _).mpr y.property⟩,
                left_inv := fun x => Subtype.ext (inv _), right_inv :=
                  fun y => Subtype.ext (inv _) }⟩
    · intro x y
      have h := equiv x (m y); change (G.Adj x (m (m y)) ↔ _) at h; rw [inv, flip] at h; tauto

-- An edge-maximal matching in a clique leaves at most one vertex uncovered, and parity rules
-- that vertex out.
/-- **Even complete graphs allow arbitrary matching choices.** If $V$ is finite with an even
number of elements, every matching of the complete graph on $V$ extends to a perfect matching.

Source: Deniz and Ekim, [Lemma 2.9, p. 4](https://arxiv.org/pdf/2202.07929v1#page=4), complete-graph direction. -/
public theorem complete_extends [Finite V] (even : Even (Nat.card V)) : Extends (⊤ :
    SimpleGraph V) := by
  classical
  let _ := Fintype.ofFinite V
  apply extends_iff.mpr; intro M max; refine ⟨max.1, Subgraph.isSpanning_iff.mpr ?_⟩
  have no := (maximal_iff_no_free_edge max.1).mp max
  have bound : M.vertsᶜ.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (fun a ha b hb => Classical.byContradiction (fun ne => no ha hb ne))
  have parity : Even M.verts.ncard := by
    rw [Set.ncard_eq_toFinset_card']; exact max.1.even_card
  obtain ⟨i, hi⟩ := parity; obtain ⟨j, hj⟩ := even; have total := Set.ncard_add_ncard_compl M.verts
  exact Set.compl_empty_iff.mp ((Set.ncard_eq_zero ..).mp (by omega))

private noncomputable def partialPartner {M : G.Subgraph} (hm : M.IsMatching) (x : M.verts) :
    M.verts := ⟨(hm x.property).choose, ((hm x.property).choose_spec.1).snd_mem⟩

private lemma pp_edge {M : G.Subgraph} (hm : M.IsMatching) (x : M.verts) : M.Adj x
    (partialPartner hm x) := (hm x.property).choose_spec.1

private lemma pp_inv {M : G.Subgraph} (hm : M.IsMatching) (x : M.verts) : partialPartner hm
    (partialPartner hm x) = x := Subtype.ext (hm.eq_of_adj_left (pp_edge hm _) (pp_edge hm x).symm)

-- Every partial matching covers equally many vertices on each side; if unfinished, it leaves
-- two free vertices on opposite sides, which are adjacent.
/-- **Finite balanced complete bipartite graphs are randomly matchable.** If $V$ is finite and
`Balanced G` holds, every matching of $G$ extends to a perfect matching.

Source: Deniz and Ekim, [Lemma 2.9, p. 4](https://arxiv.org/pdf/2202.07929v1#page=4), complete bipartite direction. -/
public theorem balanced_extends [Finite V] (balanced : Balanced G) : Extends G := by
  classical
  obtain ⟨L, sideBijection, adj⟩ := balanced
  have size := bij_size.mp sideBijection; apply extends_iff.mpr; intro M max; refine ⟨max.1, ?_⟩
  let m := partialPartner max.1
  have flip (x : M.verts) : (m x).val ∈ L ↔ x.val ∉ L := by
    have split := (adj _ _).mp (M.adj_sub (pp_edge max.1 x)); tauto
  let eqv : (L ∩ M.verts : Set V) ≃ (Lᶜ ∩ M.verts : Set V) := {
    toFun := fun x => ⟨(m ⟨x, x.property.2⟩).val, fun h => (flip _).mp h x.property.1,
      (m _).property⟩
    invFun := fun y => ⟨(m ⟨y, y.property.2⟩).val, (flip _).mpr y.property.1, (m _).property⟩
    left_inv := fun x => Subtype.ext (congrArg (fun t : M.verts => t.val) (pp_inv max.1 ⟨x,
      x.property.2⟩))
    right_inv := fun y => Subtype.ext (congrArg (fun t : M.verts => t.val) (pp_inv max.1 ⟨y,
      y.property.2⟩)) }
  have occupied : (L ∩ M.verts).ncard = (Lᶜ ∩ M.verts).ncard := Nat.card_congr eqv
  have free : (L \ M.verts).ncard = (Lᶜ \ M.verts).ncard := by
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard L M.verts
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard Lᶜ M.verts; omega
  have no := (maximal_iff_no_free_edge max.1).mp max
  have empty : L \ M.verts = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp; rintro h; obtain ⟨x, hx, fx⟩ := h
    have pos : 0 < (L \ M.verts).ncard := (Set.ncard_pos (s := L \ M.verts) ..).mpr ⟨x, hx, fx⟩
    rw [free] at pos
    obtain ⟨y, hy, fy⟩ := (Set.ncard_pos ..).mp pos
    exact no fx fy ((adj x y).mpr (Or.inl ⟨hx, hy⟩))
  have empty' : Lᶜ \ M.verts = ∅ := (Set.ncard_eq_zero ..).mp (by rw [← free, empty,
    Set.ncard_empty])
  intro x; by_cases h : x ∈ L
  · exact Set.sdiff_eq_empty.mp empty h
  · exact Set.sdiff_eq_empty.mp empty' h

/-- **Sumner's classification on the given vertex set.** A finite connected graph is
randomly matchable exactly when it is an even complete graph or is complete bipartite
with equal sides. This form returns a partition of the original labels in the bipartite case.

Source: Deniz and Ekim, [Lemma 2.9, p. 4](https://arxiv.org/pdf/2202.07929v1#page=4), attributing the classification to Sumner. -/
public theorem labeled [Finite V] (conn : G.Connected) : Extends G ↔ (G = ⊤ ∧ Even
    (Nat.card V)) ∨ Balanced G := by
  classical
  constructor
  · intro h; obtain ⟨P, p⟩ := exists_perfect h; rcases dichotomy h conn p with top | bal
    · let _ := Fintype.ofFinite V
      exact Or.inl ⟨top, by simpa only [Nat.card_eq_fintype_card] using p.even_card⟩
    · exact Or.inr bal
  · rintro (⟨rfl, even⟩ | bal)
    · exact complete_extends even
    · exact balanced_extends bal

private lemma relabel {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (all : Extends G) :
    Extends H := by
  intro M hm; obtain ⟨P, p, le⟩ := all _ (hm.map e.symm.toHom e.symm.injective)
  refine ⟨P.map e.toHom, ⟨p.1.map e.toHom e.injective, ?_⟩, ?_⟩
  · intro y; exact ⟨e.symm y, p.2 _, e.apply_symm_apply _⟩
  · simpa [← Subgraph.map_comp] using Subgraph.map_mono (f := e.toHom) le

private lemma sum_balanced (k : ℕ) : Balanced (completeBipartiteGraph (Fin k) (Fin k)) := by
  let L := Set.range (Sum.inl : Fin k → Fin k ⊕ Fin k)
  refine ⟨L, ?_, ?_⟩
  · apply bij_size.mpr
    simp only [L, Set.compl_range_inl, Set.ncard_range_of_injective Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective]
  · rintro (x | x) (y | y) <;> simp [L, completeBipartiteGraph_adj]

private lemma split_iso [Finite V] (b : Balanced G) [Nonempty V] : ∃ k : ℕ, 0 < k ∧ Nonempty
    (G ≃g completeBipartiteGraph (Fin k) (Fin k)) := by
  classical
  obtain ⟨L, sideBijection, adj⟩ := b
  have size := bij_size.mp sideBijection
  let e : completeBipartiteGraph L (Lᶜ : Set V) ≃g G := {
    toEquiv := Equiv.Set.sumCompl L
    map_rel_iff' := by
      rintro (x | x) (y | y) <;> have hx := x.property <;> have hy :=
        y.property <;> (try simp only [Set.mem_compl_iff] at hx hy) <;> simp [adj,
          completeBipartiteGraph_adj, hx, hy] }
  let f : L ≃ Fin L.ncard := Finite.equivFin _
  let g : (Lᶜ : Set V) ≃ Fin L.ncard := Finite.equivFinOfCardEq size.symm
  have pos := Finite.card_pos (α := V); have total := Set.ncard_add_ncard_compl L
  exact ⟨L.ncard, by omega, ⟨e.symm.trans (completeBipartiteGraphCongr f g)⟩⟩

/-- **The connected randomly matchable graphs, up to isomorphism.** A finite connected graph
has every inclusion-maximal matching perfect if and only if it is isomorphic to $K_{2k}$ or
to $K_{k,k}$ for some $k\ge1$.

Source: Deniz and Ekim, [Lemma 2.9, p. 4](https://arxiv.org/pdf/2202.07929v1#page=4), Sumner's randomly matchable graphs theorem. -/
public theorem sumner [Finite V] (conn : G.Connected) : (∀ M :
    G.Subgraph, Maximal Subgraph.IsMatching M → M.IsPerfectMatching) ↔ ∃ k : ℕ, 0 < k ∧
      (Nonempty (G ≃g (⊤ : SimpleGraph (Fin (2 * k)))) ∨ Nonempty (G ≃g completeBipartiteGraph
        (Fin k) (Fin k))) := by
  classical
  have : Nonempty V := conn.nonempty; rw [← extends_iff]; constructor
  · intro h; rcases (labeled conn).mp h with ⟨rfl, k, num⟩ | bal
    · have pos := Finite.card_pos (α := V)
      let e : V ≃ Fin (2 * k) := Finite.equivFinOfCardEq (by omega)
      exact ⟨k, by omega, Or.inl ⟨Iso.completeGraph e⟩⟩
    · obtain ⟨k, pos, e⟩ := split_iso bal; exact ⟨k, pos, Or.inr e⟩
  · rintro ⟨k, _, e | e⟩
    · exact relabel e.some.symm (complete_extends (by simp))
    · exact relabel e.some.symm (balanced_extends (sum_balanced k))

/-- **A partial matching completes exactly when its remainder has a perfect matching.**
Delete all covered vertices and take the actual induced graph on those left. A perfect
matching there can be joined to the original one without changing any of its edges.

Source: derived here, for the definition in Deniz and Ekim, [§2, p. 3](https://arxiv.org/pdf/2202.07929v1#page=3). -/
public theorem completion_iff_residual {M : G.Subgraph} (hm : M.IsMatching) : (∃ Q :
    G.Subgraph, Q.IsPerfectMatching ∧ M ≤ Q) ↔ ∃ N : (G.induce M.vertsᶜ).Subgraph,
      N.IsPerfectMatching := by
  classical
  let S := M.vertsᶜ; let E := Embedding.induce (G := G) S
  constructor
  · rintro ⟨Q, p, inc⟩
    let N : (G.induce S).Subgraph := {
      verts := Set.univ
      Adj := fun x y => Q.Adj x.val y.val
      adj_sub := fun h => Q.adj_sub h
      edge_vert := fun _ => trivial
      symm := ⟨fun _ _ h => h.symm⟩ }
    refine ⟨N, Subgraph.isPerfectMatching_iff.mpr ?_⟩; intro x
    obtain ⟨y, xy, unique⟩ := Subgraph.isPerfectMatching_iff.mp p x.val
    exact ⟨⟨y, missed hm p.1 inc x.property xy⟩, xy, fun z h => Subtype.ext (unique z.val h)⟩
  · rintro ⟨N, p⟩; let B := N.map E.toHom; have bm : B.IsMatching := p.1.map E.toHom E.injective
    have vb : B.verts = S := by
      ext x; change (∃ z : S, z ∈ N.verts ∧ z.val = x) ↔ x ∈ S; constructor
      · rintro ⟨z, _, rfl⟩; exact z.property
      · intro h; exact ⟨⟨x, h⟩, p.2 _, rfl⟩
    have dis : Disjoint M.support B.support := by
      rw [hm.support_eq_verts, bm.support_eq_verts, vb]; exact disjoint_compl_right
    refine ⟨M ⊔ B, ⟨hm.sup bm dis, ?_⟩, le_sup_left⟩
    rw [Subgraph.isSpanning_iff, Subgraph.verts_sup, vb]; exact M.verts.union_compl_self

/-- **Partner involution of a perfect matching is a graph automorphism.** In a randomly
matchable graph every edge remains an edge when both endpoints are replaced by their
partners. The automorphism interchanges each matched pair and fixes no vertex.

Source: derived here from the randomly matchable condition of Deniz and Ekim, [§2, pp. 3–4](https://arxiv.org/pdf/2202.07929v1#page=3). -/
public theorem partner_automorphism (all : Extends G) {P : G.Subgraph} (p :
    P.IsPerfectMatching) : ∃ e : G ≃g G, (∀ v, P.Adj v (e v)) ∧ Function.Involutive e ∧
      ∀ v, e v ≠ v := by
  let f : V ≃ V := ⟨mate p, mate p, invol p, invol p⟩
  let e : G ≃g G := {
    toEquiv := f
    map_rel_iff' := by
      intro x y; change G.Adj (mate p x) (mate p y) ↔ G.Adj x y
      exact ⟨fun h => by simpa only [invol] using mirror all p h, mirror all p⟩ }
  exact ⟨e, matched p, invol p, fun v => (P.adj_sub (matched p v)).ne.symm⟩

/-- **One neighborhood recognizes balanced complete bipartite graphs.** Let $G$ be a graph on a
finite vertex set and $r$ a vertex. Then `Balanced G` holds if and only if the neighborhood of
$r$ has as many vertices as its complement and two vertices are adjacent exactly when one lies
in that neighborhood and the other does not.

Source: derived here from the balanced bipartite case in Deniz and Ekim, [Lemma 2.9, p. 4](https://arxiv.org/pdf/2202.07929v1#page=4). -/
public theorem balanced_iff_neighbor [Finite V] (r : V) : Balanced G ↔
    (G.neighborSet r).ncard = (G.neighborSet r)ᶜ.ncard ∧ ∀ x y, G.Adj x y ↔ (G.Adj r x ∧
      ¬G.Adj r y) ∨ (¬G.Adj r x ∧ G.Adj r y) := by
  refine ⟨?_, fun h => ⟨G.neighborSet r, bij_size.mpr h.1, h.2⟩⟩; rintro ⟨L, sideBijection, adj⟩
  have size := bij_size.mp sideBijection
  by_cases side : r ∈ L
  · have eq (x : V) : G.Adj r x ↔ x ∉ L := by simp [adj, side]
    have setEq : G.neighborSet r = Lᶜ := Set.ext eq
    rw [setEq, compl_compl]; refine ⟨size.symm, fun x y => ?_⟩; rw [adj, eq, eq]; tauto
  · have eq (x : V) : G.Adj r x ↔ x ∈ L := by simp [adj, side]
    have setEq : G.neighborSet r = L := Set.ext eq
    rw [setEq]; refine ⟨size, fun x y => ?_⟩; rw [eq, eq]; exact adj x y

/-- **Finite recognition with one neighborhood.** For a finite graph $G$ and a vertex $r$,
`check G r` is true when either $G$ has an even number of vertices and is complete, or the
neighborhood of $r$ contains exactly half of the vertices and two vertices are adjacent exactly
when one lies in that neighborhood and the other does not.

Source: derived here from Deniz and Ekim, [Lemma 2.9, p. 4](https://arxiv.org/pdf/2202.07929v1#page=4). -/
@[expose] public def check [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) : Bool := decide ((Even (Fintype.card V) ∧ ∀ x y : V, x ≠ y →
      G.Adj x y) ∨ ((G.neighborFinset r).card * 2 = Fintype.card V ∧ ∀ x y, G.Adj x y ↔
        (G.Adj r x ∧ ¬G.Adj r y) ∨ (¬G.Adj r x ∧ G.Adj r y)))

/-- **Correctness of one-neighborhood recognition.** For a finite connected graph $G$ and any
vertex $r$, `check G r` is true if and only if every matching of $G$ extends to a perfect
matching.

Source: derived here from Deniz and Ekim, [Lemma 2.9, p. 4](https://arxiv.org/pdf/2202.07929v1#page=4). -/
public theorem check_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (c : G.Connected) (r :
    V) : check G r = true ↔ Extends G := by
  rw [check, decide_eq_true_eq, labeled c, balanced_iff_neighbor r, Nat.card_eq_fintype_card]
  have total := Set.ncard_add_ncard_compl (G.neighborSet r); rw [Nat.card_eq_fintype_card] at total
  have count : (G.neighborSet r).ncard = (G.neighborFinset r).card := Set.ncard_eq_toFinset_card' _
  have top : (∀ x y : V, x ≠ y → G.Adj x y) ↔ G = ⊤ := by
    constructor
    · intro h; ext x y; exact ⟨fun e => e.ne, h x y⟩
    · rintro rfl; exact fun _ _ => id
  rw [top, count]; rw [count] at total
  have half : (G.neighborFinset r).card * 2 = Fintype.card V ↔ (G.neighborFinset r).card =
    (G.neighborSet r)ᶜ.ncard := by
    omega
  rw [half, and_comm (a := Even (Fintype.card V))]

/-- **Rejection has a stuck matching witness.** A finite graph is not randomly matchable if and
only if some matching misses a vertex and leaves no two uncovered vertices adjacent.

Source: derived here from the maximal-matching form of Deniz and Ekim, [§2, pp. 3–4](https://arxiv.org/pdf/2202.07929v1#page=3). -/
public theorem not_extends_iff [Finite V] : ¬Extends G ↔ ∃ (M : G.Subgraph) (v :
    V), M.IsMatching ∧ v ∉ M.verts ∧ ∀ ⦃x y⦄, x ∉ M.verts → y ∉ M.verts → ¬G.Adj x y := by
  classical
  rw [extends_iff]; constructor
  · intro no
    push Not at no
    obtain ⟨M, m, h⟩ := no
    have miss : ¬∀ v, v ∈ M.verts := fun all => h ⟨m.1, all⟩
    push Not at miss
    obtain ⟨v, hv⟩ := miss; exact ⟨M, v, m.1, hv, (maximal_iff_no_free_edge m.1).mp m⟩
  · rintro ⟨M, v, m, hv, no⟩ all; exact hv ((all M ((maximal_iff_no_free_edge m).mpr no)).2 v)

end SimpleGraph.RandomMatching
