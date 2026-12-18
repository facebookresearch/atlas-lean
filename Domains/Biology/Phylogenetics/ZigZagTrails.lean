/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeBasedNetworks
public import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card

/-!
# Maximal zig-zag trails of a rooted binary phylogenetic network

A *zig-zag trail* of a rooted binary phylogenetic network `N`
(`Domains.Biology.Phylogenetics.TreeBasedNetworks.RootedBinaryPhyloNetwork`) is a nonempty set of
arcs that can be listed without repetition as `a₁, …, a_m` so that consecutive arcs share their head
or their tail (`RootedBinaryPhyloNetwork.IsZigZagTrail`; the subgraph it induces is connected). It
is *maximal* when no zig-zag trail properly contains it. A maximal zig-zag trail with `m` arcs is
one of four types (Hayamizu, Section 4.1):

* a **crown** (`RootedBinaryPhyloNetwork.IsCrown`): `m ≥ 4` is even and the last arc shares an end
  with the first, `v₀ < v₁ > v₂ < ⋯ > v_{m-2} < v_{m-1} > v_m = v₀`;
* an **N-fence** (`RootedBinaryPhyloNetwork.IsNFence`): not a crown and `m` odd,
  `v₀ > v₁ < v₂ > ⋯ > v_{m-2} < v_{m-1} > v_m`;
* an **M-fence** (`RootedBinaryPhyloNetwork.IsMFence`): not a crown, `m` even, and the first two
  arcs share their tail, `v₀ < v₁ > v₂ < ⋯ > v_{m-2} < v_{m-1} > v_m`, both endpoints being heads
  of arcs;
* a **W-fence** (`RootedBinaryPhyloNetwork.IsWFence`): not a crown, `m` even, and the first two arcs
  share their head, `v₀ > v₁ < v₂ > ⋯ < v_{m-2} > v_{m-1} < v_m`, both endpoints being tails of
  arcs.

The structure theorem (`RootedBinaryPhyloNetwork.existsUnique_isTrailDecomposition`) says that the
arcs of `N` are partitioned in exactly one way into maximal zig-zag trails
(`RootedBinaryPhyloNetwork.IsTrailDecomposition`). In Hayamizu's characterization of the sets of
arcs of the subdivision trees of a tree-based network (Theorem 4.8) the arcs of a trail
`a₁, …, a_m` are selected by a `0`–`1` word of length `m`: `crownPatterns`, `nFencePatterns` and
`mFencePatterns` give the positions of the `1`s, and `RootedBinaryPhyloNetwork.subdivisionFamily`
the resulting sets of arcs.
`RootedBinaryPhyloNetwork.trailCount` is `α(Z)` of Hayamizu's equation (3).

## Main definitions

* `RootedBinaryPhyloNetwork.IsZigZagTrail`, `RootedBinaryPhyloNetwork.IsMaximalZigZagTrail`,
  `RootedBinaryPhyloNetwork.IsTrailDecomposition`;
* `RootedBinaryPhyloNetwork.IsCrown`, `RootedBinaryPhyloNetwork.IsNFence`,
  `RootedBinaryPhyloNetwork.IsMFence`, `RootedBinaryPhyloNetwork.IsWFence`;
* `crownPatterns`, `nFencePatterns`, `mFencePatterns`, `RootedBinaryPhyloNetwork.subdivisionFamily`,
  `RootedBinaryPhyloNetwork.trailCount`.

## Main results

* `RootedBinaryPhyloNetwork.existsUnique_isTrailDecomposition`: **the structure theorem**, every
  rooted binary phylogenetic network has a unique decomposition of its arcs into maximal zig-zag
  trails (Hayamizu, Theorem 4.2);
* `RootedBinaryPhyloNetwork.IsMaximalZigZagTrail.isCrown_or_isNFence_or_isMFence_or_isWFence`:
  every maximal zig-zag trail is of one of the four types;
* `RootedBinaryPhyloNetwork.not_isMFence_and_isWFence` and
  `RootedBinaryPhyloNetwork.IsMaximalZigZagTrail.exactly_one_type`: no trail is both an M-fence
  and a W-fence, and every maximal zig-zag trail is of exactly one of the four types;
* `RootedBinaryPhyloNetwork.isMaximalZigZagTrail_of_closed`: a zig-zag trail that contains every
  arc sharing an end with one of its arcs is maximal;
* `card_crownPatterns`, `card_nFencePatterns`, `card_mFencePatterns`: the families of equation (1)
  have `2`, `1` and `m / 2` members, the values of `α(Z)` for a crown, an N-fence and an M-fence
  (Hayamizu, equation (3)); `ncard_arcSets_crownPatterns`, `ncard_arcSets_nFencePatterns` and
  `ncard_arcSets_mFencePatterns` give the same numbers for the sets of arcs selected from a
  trail listed without repetition.

## References

* M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its implications
  for tree-based networks*, SIAM J. Discrete Math. 35 (2021) 2490–2516, doi:10.1137/19m1297403
  (arXiv:1811.05849), Sections 4 and 5; numbering follows arXiv:1811.05849v4, the version read.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeBasedNetworks

namespace RootedBinaryPhyloNetwork

variable {X V : Type*} [Finite V] (N : RootedBinaryPhyloNetwork X V)

/-! ### Degrees -/

/-- Every vertex has at most two parents. -/
theorem inDeg_le_two (v : V) : inDeg N.graph v ≤ 2 := by
  by_cases hv : v = N.root
  · subst hv
    rw [N.inDeg_root]
    omega
  · by_cases hl : v ∈ Set.range N.leaf
    · have := ((N.mem_range_leaf v).1 hl).1
      omega
    · rcases N.degree_cases v hv hl with h | h <;> omega

/-- Every vertex has at most two children. -/
theorem outDeg_le_two (v : V) : outDeg N.graph v ≤ 2 := by
  by_cases hv : v = N.root
  · subst hv
    rcases N.outDeg_root with h | h <;> omega
  · by_cases hl : v ∈ Set.range N.leaf
    · have := ((N.mem_range_leaf v).1 hl).2
      omega
    · rcases N.degree_cases v hv hl with h | h <;> omega

/-- The root is the only vertex of in-degree `0`, as Hayamizu's Definition 2.1 asks. -/
theorem eq_root_of_inDeg_eq_zero {v : V} (h : inDeg N.graph v = 0) : v = N.root := by
  by_contra hv
  by_cases hl : v ∈ Set.range N.leaf
  · have := ((N.mem_range_leaf v).1 hl).1
    omega
  · rcases N.degree_cases v hv hl with h' | h' <;> omega

/-- No three distinct arcs have the same head: a vertex has at most two parents. -/
theorem not_three_head {a b c : N.Arc} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a.head = b.head) (h2 : a.head = c.head) : False := by
  have hta : a.tail ≠ b.tail := fun h => hab (Arc.ext' N h h1)
  have htb : a.tail ≠ c.tail := fun h => hac (Arc.ext' N h h2)
  have htc : b.tail ≠ c.tail := fun h => hbc (Arc.ext' N h (h1.symm.trans h2))
  have hsub : ({a.tail, b.tail, c.tail} : Set V) ⊆ {u | N.graph.Adj u a.head} := by
    intro u hu
    rcases hu with rfl | rfl | rfl
    · exact a.adj
    · change N.graph.Adj _ a.head
      rw [h1]
      exact b.adj
    · change N.graph.Adj _ a.head
      rw [h2]
      exact c.adj
  have h3 : ({a.tail, b.tail, c.tail} : Set V).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨_, _, _, hta, htb, htc, rfl⟩
  have h5 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h4 : ({u | N.graph.Adj u a.head} : Set V).ncard = inDeg N.graph a.head := by
    unfold inDeg
    rw [← Nat.card_coe_set_eq]
    rfl
  have := N.inDeg_le_two a.head
  omega

/-- No three distinct arcs have the same tail: a vertex has at most two children. -/
theorem not_three_tail {a b c : N.Arc} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a.tail = b.tail) (h2 : a.tail = c.tail) : False := by
  have hta : a.head ≠ b.head := fun h => hab (Arc.ext' N h1 h)
  have htb : a.head ≠ c.head := fun h => hac (Arc.ext' N h2 h)
  have htc : b.head ≠ c.head := fun h => hbc (Arc.ext' N (h1.symm.trans h2) h)
  have hsub : ({a.head, b.head, c.head} : Set V) ⊆ {w | N.graph.Adj a.tail w} := by
    intro u hu
    rcases hu with rfl | rfl | rfl
    · exact a.adj
    · change N.graph.Adj a.tail _
      rw [h1]
      exact b.adj
    · change N.graph.Adj a.tail _
      rw [h2]
      exact c.adj
  have h3 : ({a.head, b.head, c.head} : Set V).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨_, _, _, hta, htb, htc, rfl⟩
  have h5 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h4 : ({w | N.graph.Adj a.tail w} : Set V).ncard = outDeg N.graph a.tail := by
    unfold outDeg
    rw [← Nat.card_coe_set_eq]
    rfl
  have := N.outDeg_le_two a.tail
  omega

/-! ### Zig-zag trails and their decomposition -/

/-- Two arcs **share an end** when they have the same head or the same tail. -/
def ShareEnd (a b : N.Arc) : Prop :=
  a.head = b.head ∨ a.tail = b.tail

theorem ShareEnd.symm {N : RootedBinaryPhyloNetwork X V} {a b : N.Arc} (h : N.ShareEnd a b) :
    N.ShareEnd b a :=
  h.imp Eq.symm Eq.symm

instance : Std.Symm N.ShareEnd :=
  ⟨fun _ _ h => ShareEnd.symm h⟩

/-- A list of arcs **lists a zig-zag trail**: it is nonempty, has no repetition, and consecutive
arcs share their head or their tail. -/
def IsOrderedTrail (l : List N.Arc) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ l.IsChain N.ShareEnd

/-- A set `Z` of arcs of `N` is a **zig-zag trail** (Hayamizu, Section 4.1): `Z` is the set of arcs
of a nonempty list without repetition `a₁, …, a_m` in which consecutive arcs share their head or
their tail. The subgraph of `N` induced by `Z` is then a connected subgraph with at least one arc,
and subgraphs are compared by their arc sets. -/
def IsZigZagTrail (Z : Set N.Arc) : Prop :=
  ∃ l : List N.Arc, N.IsOrderedTrail l ∧ {a | a ∈ l} = Z

/-- A zig-zag trail is **maximal** when no zig-zag trail of `N` properly contains it. -/
def IsMaximalZigZagTrail (Z : Set N.Arc) : Prop :=
  N.IsZigZagTrail Z ∧ ∀ Z' : Set N.Arc, N.IsZigZagTrail Z' → Z ⊆ Z' → Z' = Z

/-- A set `𝒵` of sets of arcs is a **decomposition of `N` into maximal zig-zag trails** (Hayamizu,
Theorem 4.2): each member is a maximal zig-zag trail, and every arc of `N` lies in exactly one
member, so that the members are nonempty, pairwise disjoint and cover the arcs. -/
def IsTrailDecomposition (𝒵 : Set (Set N.Arc)) : Prop :=
  (∀ Z ∈ 𝒵, N.IsMaximalZigZagTrail Z) ∧ ∀ a : N.Arc, ∃! Z, Z ∈ 𝒵 ∧ a ∈ Z

/-- No arc has three distinct arcs sharing an end with it: two of them would share the head, or
two the tail, of the arc, which then would have three arcs with a common head or tail. -/
theorem not_three_neighbors {a x y z : N.Arc} (hx : N.ShareEnd x a) (hy : N.ShareEnd y a)
    (hz : N.ShareEnd z a) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : False := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> first
    | exact N.not_three_head hax hay hxy hx.symm hy.symm
    | exact N.not_three_head hax haz hxz hx.symm hz.symm
    | exact N.not_three_head hay haz hyz hy.symm hz.symm
    | exact N.not_three_tail hax hay hxy hx.symm hy.symm
    | exact N.not_three_tail hax haz hxz hx.symm hz.symm
    | exact N.not_three_tail hay haz hyz hy.symm hz.symm

theorem isOrderedTrail_singleton (a : N.Arc) : N.IsOrderedTrail [a] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton a, List.isChain_singleton a⟩

theorem isOrderedTrail_reverse {l : List N.Arc} (h : N.IsOrderedTrail l) :
    N.IsOrderedTrail l.reverse := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun h => h1 (List.reverse_eq_nil_iff.1 h), List.nodup_reverse.2 h2, ?_⟩
  exact List.isChain_reverse.2 (h3.imp fun a b h => ShareEnd.symm h)

/-- A new arc sharing an end with the first arc of a listed trail extends it at the front. -/
theorem isOrderedTrail_cons {a b : N.Arc} {t : List N.Arc} (h : N.IsOrderedTrail (a :: t))
    (hb : b ∉ a :: t) (hba : N.ShareEnd b a) : N.IsOrderedTrail (b :: a :: t) := by
  obtain ⟨-, h2, h3⟩ := h
  exact ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨hb, h2⟩, List.IsChain.cons_cons hba h3⟩

/-- **Extending a listed trail.** In a rooted binary network, an arc outside a listed trail that
shares an end with an arc of the trail can be added to the list, at the front or at the back: an
arc in the middle of the list already has its two neighbours, and a third arc sharing an end with
it would give three arcs with a common head or a common tail. -/
theorem exists_isOrderedTrail_insert {l : List N.Arc} (hl : N.IsOrderedTrail l) {a b : N.Arc}
    (ha : a ∈ l) (hb : b ∉ l) (hba : N.ShareEnd b a) :
    ∃ l' : List N.Arc, N.IsOrderedTrail l' ∧ {x | x ∈ l'} = insert b {x | x ∈ l} := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.eq_nil_or_concat s with rfl | ⟨s', p, rfl⟩
  · refine ⟨b :: a :: t, N.isOrderedTrail_cons hl hb hba, ?_⟩
    ext x
    simp
  · simp only [List.concat_eq_append] at hl hb ha
    rcases t with _ | ⟨q, t'⟩
    · -- the arc `a` is the last of the list: extend at the back, by reversing twice
      have hr := N.isOrderedTrail_reverse hl
      have hr' : N.IsOrderedTrail (a :: (s' ++ [p]).reverse) := by simpa using hr
      have hb' : b ∉ a :: (s' ++ [p]).reverse := by
        simp at hb ⊢
        tauto
      have h := N.isOrderedTrail_cons hr' hb' hba
      refine ⟨(b :: a :: (s' ++ [p]).reverse).reverse, N.isOrderedTrail_reverse h, ?_⟩
      ext x
      simp
      tauto
    · -- the arc `a` has a neighbour on each side, and `b` would be a third one
      exfalso
      have hnd := hl.2.1
      have hch := hl.2.2
      have hnd3 : [p, a, q].Nodup :=
        hnd.sublist (show [p, a, q] <:+: (s' ++ [p]) ++ a :: q :: t' from ⟨s', t', by simp⟩).sublist
      have hpa : N.ShareEnd p a :=
        List.isChain_pair.1 (hch.infix
          (show [p, a] <:+: (s' ++ [p]) ++ a :: q :: t' from ⟨s', q :: t', by simp⟩))
      have haq : N.ShareEnd a q :=
        List.isChain_pair.1 (hch.infix
          (show [a, q] <:+: (s' ++ [p]) ++ a :: q :: t' from ⟨s' ++ [p], t', by simp⟩))
      have hbp : b ≠ p := fun h => hb (by simp [h])
      have hbq : b ≠ q := fun h => hb (by simp [h])
      have hba' : b ≠ a := fun h => hb (by simp [h])
      have hpq : p ≠ q := fun h => by simp [h] at hnd3
      have hap : a ≠ p := fun h => by simp [h] at hnd3
      have haq' : a ≠ q := fun h => by simp [h] at hnd3
      exact N.not_three_neighbors hpa haq.symm hba hap haq' hba'.symm hpq hbp.symm hbq.symm

/-- A maximal zig-zag trail contains every arc that shares an end with one of its arcs: otherwise
the arc could be added to a list of the trail (`exists_isOrderedTrail_insert`), giving a larger
zig-zag trail. -/
theorem IsMaximalZigZagTrail.mem_of_shareEnd {N : RootedBinaryPhyloNetwork X V}
    {Z : Set N.Arc} (hZ : N.IsMaximalZigZagTrail Z) {a b : N.Arc} (ha : a ∈ Z)
    (hba : N.ShareEnd b a) : b ∈ Z := by
  by_contra hb
  obtain ⟨⟨l, hl, rfl⟩, hmax⟩ := hZ
  obtain ⟨l', hl', hset⟩ := N.exists_isOrderedTrail_insert hl ha hb hba
  have heq := hmax {x | x ∈ l'} ⟨l', hl', rfl⟩ (by rw [hset]; exact Set.subset_insert _ _)
  have hmem : b ∈ {x | x ∈ l'} := by
    rw [hset]
    exact Set.mem_insert _ _
  rw [heq] at hmem
  exact hb hmem

/-- In a list in which consecutive elements are related by a symmetric relation, any two elements
are linked by a chain of related elements. -/
theorem reflTransGen_of_isChain {α : Type*} {R : α → α → Prop} [Std.Symm R] :
    ∀ {l : List α}, l.IsChain R → ∀ {x y : α}, x ∈ l → y ∈ l → Relation.ReflTransGen R x y
  | [], _, x, _, hx, _ => by simp at hx
  | [z], _, x, y, hx, hy => by
    simp only [List.mem_singleton] at hx hy
    subst hx
    subst hy
    exact Relation.ReflTransGen.refl
  | z :: w :: t, h, x, y, hx, hy => by
    rw [List.isChain_cons_cons] at h
    have reach : ∀ {u : α}, u ∈ z :: w :: t → Relation.ReflTransGen R z u := by
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head h.1
          (reflTransGen_of_isChain h.2 (List.mem_cons_self ..) hu)
    exact (Std.Symm.symm _ _ (reach hx)).trans (reach hy)

/-- Any two arcs of a listed trail are linked by a chain of arcs sharing ends. -/
theorem IsOrderedTrail.reflTransGen {N : RootedBinaryPhyloNetwork X V} {l : List N.Arc}
    (hl : N.IsOrderedTrail l) {x y : N.Arc} (hx : x ∈ l) (hy : y ∈ l) :
    Relation.ReflTransGen N.ShareEnd x y :=
  reflTransGen_of_isChain hl.2.2 hx hy

/-- **Two maximal zig-zag trails with an arc in common are equal**: the second is contained in the
first, because each arc of it is joined to the common arc by a chain of arcs sharing ends, and the
first contains every arc sharing an end with one of its arcs. -/
theorem IsMaximalZigZagTrail.subset_of_mem {N : RootedBinaryPhyloNetwork X V}
    {Z Z' : Set N.Arc} (hZ : N.IsMaximalZigZagTrail Z)
    (hZ' : N.IsMaximalZigZagTrail Z') {a : N.Arc} (ha : a ∈ Z) (ha' : a ∈ Z') : Z' ⊆ Z := by
  obtain ⟨l, hl, rfl⟩ := hZ'.1
  have key : ∀ c, Relation.ReflTransGen N.ShareEnd a c → c ∈ Z := by
    intro c hc
    induction hc with
    | refl => exact ha
    | tail _ hcb ih => exact hZ.mem_of_shareEnd ih (ShareEnd.symm hcb)
  intro b hb
  exact key b (hl.reflTransGen ha' hb)

theorem IsMaximalZigZagTrail.eq_of_mem {N : RootedBinaryPhyloNetwork X V}
    {Z Z' : Set N.Arc} (hZ : N.IsMaximalZigZagTrail Z)
    (hZ' : N.IsMaximalZigZagTrail Z') {a : N.Arc} (ha : a ∈ Z) (ha' : a ∈ Z') : Z = Z' :=
  Set.Subset.antisymm (hZ'.subset_of_mem hZ ha' ha) (hZ.subset_of_mem hZ' ha ha')

/-- A zig-zag trail containing every arc that shares an end with one of its arcs is maximal: any
larger zig-zag trail is joined to it by chains of arcs sharing ends. -/
theorem isMaximalZigZagTrail_of_closed {Z : Set N.Arc} (hZ : N.IsZigZagTrail Z)
    (hcl : ∀ a ∈ Z, ∀ b, N.ShareEnd b a → b ∈ Z) : N.IsMaximalZigZagTrail Z := by
  refine ⟨hZ, fun Z' hZ' hle => ?_⟩
  obtain ⟨a, ha⟩ : Z.Nonempty := by
    obtain ⟨l, hl, rfl⟩ := hZ
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl.1
    exact ⟨x, hx⟩
  obtain ⟨l, hl, rfl⟩ := hZ'
  refine Set.Subset.antisymm ?_ hle
  have key : ∀ c, Relation.ReflTransGen N.ShareEnd a c → c ∈ Z := by
    intro c hc
    induction hc with
    | refl => exact ha
    | tail _ hcb ih => exact hcl _ ih _ (ShareEnd.symm hcb)
  intro b hb
  exact key b (hl.reflTransGen (hle ha) hb)

/-- Every arc lies in a maximal zig-zag trail: the set of zig-zag trails containing it is finite
and contains `{a}`. -/
theorem exists_isMaximalZigZagTrail_mem (a : N.Arc) :
    ∃ Z, N.IsMaximalZigZagTrail Z ∧ a ∈ Z := by
  have hne : {Z : Set N.Arc | N.IsZigZagTrail Z ∧ a ∈ Z}.Nonempty :=
    ⟨{a}, ⟨[a], N.isOrderedTrail_singleton a, by ext; simp⟩, rfl⟩
  obtain ⟨Z, hZ⟩ := (Set.toFinite {Z : Set N.Arc | N.IsZigZagTrail Z ∧ a ∈ Z}).exists_maximal hne
  exact ⟨Z, ⟨hZ.1.1, fun Z' hZ' hle =>
    Set.Subset.antisymm (hZ.2 ⟨hZ', hle hZ.1.2⟩ hle) hle⟩, hZ.1.2⟩

/-- **The structure theorem** (Hayamizu, Theorem 4.2): every rooted binary phylogenetic network
has a unique decomposition into maximal zig-zag trails. The decomposition consists of all the
maximal zig-zag trails of `N`. -/
theorem existsUnique_isTrailDecomposition : ∃! 𝒵 : Set (Set N.Arc), N.IsTrailDecomposition 𝒵 := by
  refine ⟨{Z | N.IsMaximalZigZagTrail Z}, ⟨fun Z hZ => hZ, fun a => ?_⟩, ?_⟩
  · obtain ⟨Z, hZ, ha⟩ := N.exists_isMaximalZigZagTrail_mem a
    exact ⟨Z, ⟨hZ, ha⟩, fun Z' ⟨hZ', ha'⟩ => (hZ.eq_of_mem hZ' ha ha').symm⟩
  · rintro 𝒵 ⟨hmax, hcover⟩
    ext Z
    constructor
    · exact hmax Z
    · intro hZ
      obtain ⟨a, ha⟩ : Z.Nonempty := by
        obtain ⟨⟨l, hl, rfl⟩, -⟩ := hZ
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl.1
        exact ⟨x, hx⟩
      obtain ⟨Z', ⟨hZ'𝒵, ha'⟩, -⟩ := hcover a
      rwa [hZ.eq_of_mem (hmax Z' hZ'𝒵) ha ha']

/-! ### The four types of maximal zig-zag trail -/

/-- A maximal zig-zag trail is a **crown** (Hayamizu, Section 4.1) when it can be listed as
`a₁, …, a_m` with `m ≥ 4` even and the last arc sharing an end with the first, which is the form
`v₀ < v₁ > v₂ < ⋯ > v_{m-2} < v_{m-1} > v_m = v₀` (the trail closes up). -/
def IsCrown (Z : Set N.Arc) : Prop :=
  N.IsMaximalZigZagTrail Z ∧ ∃ l : List N.Arc, N.IsOrderedTrail l ∧ {a | a ∈ l} = Z ∧
    4 ≤ l.length ∧ Even l.length ∧ ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ N.ShareEnd b a

/-- A maximal zig-zag trail which is not a crown is a **fence**; it is an **N-fence** when its
number `m` of arcs is odd, `v₀ > v₁ < v₂ > ⋯ > v_{m-2} < v_{m-1} > v_m` (Hayamizu, Section 4.1). -/
def IsNFence (Z : Set N.Arc) : Prop :=
  N.IsMaximalZigZagTrail Z ∧ ¬ N.IsCrown Z ∧ Odd Z.ncard

/-- A fence with an even number `m ≥ 2` of arcs is an **M-fence** when, listed as `a₁, …, a_m`, its
first two arcs share their tail, as in the pattern `v₀ < v₁ > v₂ < ⋯ > v_{m-2} < v_{m-1} > v_m` of
the paper's M-fence, whose endpoints are heads of arcs (Hayamizu, Section 4.1). -/
def IsMFence (Z : Set N.Arc) : Prop :=
  N.IsMaximalZigZagTrail Z ∧ ¬ N.IsCrown Z ∧ Even Z.ncard ∧
    ∃ (l : List N.Arc) (a b : N.Arc) (t : List N.Arc),
      N.IsOrderedTrail l ∧ {x | x ∈ l} = Z ∧ l = a :: b :: t ∧ a.tail = b.tail

/-- A fence with an even number `m ≥ 2` of arcs is a **W-fence** when, listed as `a₁, …, a_m`, its
first two arcs share their head, as in the pattern `v₀ > v₁ < v₂ > ⋯ < v_{m-2} > v_{m-1} < v_m` of
the paper's W-fence, whose endpoints are tails of arcs (Hayamizu, Section 4.1). -/
def IsWFence (Z : Set N.Arc) : Prop :=
  N.IsMaximalZigZagTrail Z ∧ ¬ N.IsCrown Z ∧ Even Z.ncard ∧
    ∃ (l : List N.Arc) (a b : N.Arc) (t : List N.Arc),
      N.IsOrderedTrail l ∧ {x | x ∈ l} = Z ∧ l = a :: b :: t ∧ a.head = b.head

open Classical in
/-- The number of arcs of a trail listed without repetition is the length of the list. -/
theorem ncard_eq_length {l : List N.Arc} (hl : l.Nodup) :
    ({a | a ∈ l} : Set N.Arc).ncard = l.length := by
  have : ({a | a ∈ l} : Set N.Arc) = ↑l.toFinset := by
    ext a
    simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hl]

/-- A crown has at least four arcs. -/
theorem IsCrown.four_le_ncard {N : RootedBinaryPhyloNetwork X V} {Z : Set N.Arc}
    (h : N.IsCrown Z) : 4 ≤ Z.ncard := by
  obtain ⟨-, l, hl, hlZ, h4, -⟩ := h
  rw [← hlZ, ncard_eq_length N hl.2.1]
  exact h4

/-- **Every maximal zig-zag trail is a crown, an N-fence, an M-fence or a W-fence** (Hayamizu,
Section 4.1). -/
theorem IsMaximalZigZagTrail.isCrown_or_isNFence_or_isMFence_or_isWFence
    {N : RootedBinaryPhyloNetwork X V} {Z : Set N.Arc} (hZ : N.IsMaximalZigZagTrail Z) :
    N.IsCrown Z ∨ N.IsNFence Z ∨ N.IsMFence Z ∨ N.IsWFence Z := by
  by_cases hc : N.IsCrown Z
  · exact Or.inl hc
  obtain ⟨l, hl, hlZ⟩ := hZ.1
  have hn : Z.ncard = l.length := by
    rw [← hlZ]
    exact ncard_eq_length N hl.2.1
  rcases Nat.even_or_odd l.length with he | ho
  · right
    right
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd rfl hl.1
    · simp at he
    · have hab : N.ShareEnd a b := (List.isChain_cons_cons.1 hl.2.2).1
      rcases hab with h | h
      · exact Or.inr ⟨hZ, hc, hn ▸ he, _, a, b, t, hl, hlZ, rfl, h⟩
      · exact Or.inl ⟨hZ, hc, hn ▸ he, _, a, b, t, hl, hlZ, rfl, h⟩
  · exact Or.inr (Or.inl ⟨hZ, hc, hn ▸ ho⟩)

/-- In a listing of arcs without repetition whose consecutive arcs share an end and whose first two
arcs share their tail, every arc of an even-length listing has another arc of the listing with
the same tail: the pairs of arcs `(a₁, a₂)`, `(a₃, a₄)`, … share tails, because two consecutive
pairs cannot share the same tail or the same head (that would give three arcs with a common tail
or head). -/
theorem exists_tail_partner : ∀ (l : List N.Arc), l.Nodup → l.IsChain N.ShareEnd →
    Even l.length → (∀ x y t, l = x :: y :: t → x.tail = y.tail) →
    ∀ c ∈ l, ∃ d ∈ l, d ≠ c ∧ d.tail = c.tail
  | [], _, _, _, _, c, hc => by simp at hc
  | [x], _, _, he, _, _, _ => by simp at he
  | [x, y], hnd, _, _, hfirst, c, hc => by
    have hxy : x.tail = y.tail := hfirst x y [] rfl
    have hnxy : x ≠ y := by
      intro h
      subst h
      simp at hnd
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨y, by simp, hnxy.symm, hxy.symm⟩
    · simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨x, by simp, hnxy, hxy⟩
  | [x, y, z], _, _, he, _, _, _ => by
    obtain ⟨r, hr⟩ := he
    simp at hr
    omega
  | x :: y :: z :: w :: t2, hnd, hch, he, hfirst, c, hc => by
    have hxy : x.tail = y.tail := hfirst x y (z :: w :: t2) rfl
    simp only [List.isChain_cons_cons] at hch
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hxy', hxz, hxw, hxt⟩, ⟨hyz, hyw, hyt⟩, ⟨hzw, hzt⟩, hnd2⟩ := hnd
    have hyz' : y.head = z.head := by
      rcases hch.2.1 with h | h
      · exact h
      · exact (N.not_three_tail hxy' hxz hyz hxy (hxy.trans h)).elim
    have hzw' : z.tail = w.tail := by
      rcases hch.2.2.1 with h | h
      · exact (N.not_three_head hyz hyw hzw hyz' (hyz'.trans h)).elim
      · exact h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨y, by simp, fun h => hxy' h.symm, hxy.symm⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨x, by simp, hxy', hxy⟩
    obtain ⟨d, hd, hdc, hdt⟩ := exists_tail_partner (z :: w :: t2)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; exact ⟨⟨hzw, hzt⟩, hnd2⟩)
      (by simp only [List.isChain_cons_cons]; exact hch.2.2)
      (by obtain ⟨r, hr⟩ := he; exact ⟨r - 1, by simp at hr ⊢; omega⟩)
      (by
        intro x' y' t' h
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact hzw')
      c hc
    exact ⟨d, by simp at hd ⊢; tauto, hdc, hdt⟩

/-- In a W-fence, the first arc of a listing has no other arc of the fence with the same tail: such
an arc would be a third neighbour of an arc of the middle of the listing, or would close the listing
into a crown. -/
theorem IsWFence.exists_no_tail_partner {N : RootedBinaryPhyloNetwork X V} {Z : Set N.Arc}
    (hW : N.IsWFence Z) : ∃ a ∈ Z, ∀ d ∈ Z, d ≠ a → d.tail ≠ a.tail := by
  obtain ⟨hmax, hnc, he, l, a, b, t, hl, hlZ, rfl, hah⟩ := hW
  have haZ : a ∈ Z := by
    rw [← hlZ]
    simp
  refine ⟨a, haZ, fun d hd hda hdt => ?_⟩
  have hd' : d ∈ a :: b :: t := by
    rw [← hlZ] at hd
    exact hd
  have hnd := hl.2.1
  have hlen : (a :: b :: t).length = Z.ncard := by
    rw [← hlZ]
    exact (ncard_eq_length N hnd).symm
  have hdb : d ≠ b := by
    rintro rfl
    have hab : a = d := Arc.ext' N hdt.symm hah
    exact (List.nodup_cons.1 hnd).1 (by simp [hab])
  have hdr : d ∈ b :: t := (List.mem_cons.1 hd').resolve_left hda
  obtain ⟨s, u, hr⟩ := List.append_of_mem hdr
  rcases List.eq_nil_or_concat s with rfl | ⟨s', p, rfl⟩
  · simp only [List.nil_append, List.cons.injEq] at hr
    exact hdb hr.1.symm
  · simp only [List.concat_eq_append] at hr
    rw [hr] at hl hlZ hnd hlen
    have hch := hl.2.2
    rcases u with _ | ⟨q, u'⟩
    · exact hnc ⟨hmax, a :: (s' ++ [p] ++ [d]), hl, hlZ, by
          obtain ⟨r, hr'⟩ := he
          simp at hlen hr' ⊢
          omega,
        by
          rw [hlen]
          exact he,
        a, d, by simp, by
          rw [show a :: (s' ++ [p] ++ [d]) = (a :: s' ++ [p]) ++ [d] by simp]
          exact List.getLast?_concat .., Or.inr hdt⟩
    · have hpd : N.ShareEnd p d :=
        List.isChain_pair.1 (hch.infix (show [p, d] <:+: a :: (s' ++ [p] ++ d :: q :: u') from
          ⟨a :: s', q :: u', by simp⟩))
      have hdq : N.ShareEnd d q :=
        List.isChain_pair.1 (hch.infix (show [d, q] <:+: a :: (s' ++ [p] ++ d :: q :: u') from
          ⟨a :: (s' ++ [p]), u', by simp⟩))
      have hnd3 : [p, d, q].Nodup :=
        hnd.sublist (show [p, d, q] <:+: a :: (s' ++ [p] ++ d :: q :: u') from
          ⟨a :: s', u', by simp⟩).sublist
      have ha := (List.nodup_cons.1 hnd).1
      exact N.not_three_neighbors hpd hdq.symm (Or.inr hdt.symm) (fun h => by simp [h] at hnd3)
        (fun h => by simp [h] at hnd3) hda
        (fun h => by simp [h] at hnd3)
        (fun h => ha (by simp [h])) (fun h => ha (by simp [h]))

/-- In an M-fence, every arc has another arc of the fence with the same tail. -/
theorem IsMFence.exists_tail_partner {N : RootedBinaryPhyloNetwork X V} {Z : Set N.Arc}
    (hM : N.IsMFence Z) : ∀ c ∈ Z, ∃ d ∈ Z, d ≠ c ∧ d.tail = c.tail := by
  obtain ⟨-, -, he, l, a, b, t, hl, hlZ, rfl, hab⟩ := hM
  have hlen : (a :: b :: t).length = Z.ncard := by
    rw [← hlZ]
    exact (ncard_eq_length N hl.2.1).symm
  intro c hc
  have hc' : c ∈ a :: b :: t := by
    rw [← hlZ] at hc
    exact hc
  obtain ⟨d, hd, hdc, hdt⟩ := N.exists_tail_partner (a :: b :: t) hl.2.1 hl.2.2
    (by rw [hlen]; exact he)
    (by
      intro x y t' h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hab) c hc'
  exact ⟨d, by rw [← hlZ]; exact hd, hdc, hdt⟩

/-- **A zig-zag trail is not both an M-fence and a W-fence.** Every arc of an M-fence has another
arc of the fence with the same tail, but the first arc of a listing of a W-fence has none. -/
theorem not_isMFence_and_isWFence (Z : Set N.Arc) : ¬ (N.IsMFence Z ∧ N.IsWFence Z) := by
  rintro ⟨hM, hW⟩
  obtain ⟨a, ha, hno⟩ := hW.exists_no_tail_partner
  obtain ⟨d, hd, hda, hdt⟩ := hM.exists_tail_partner a ha
  exact hno d hd hda hdt

/-- **A maximal zig-zag trail is of exactly one of the four types** (Hayamizu, Section 4.1): it is
a crown, an N-fence, an M-fence or a W-fence, and no two of these hold. -/
theorem IsMaximalZigZagTrail.exactly_one_type {N : RootedBinaryPhyloNetwork X V} {Z : Set N.Arc}
    (hZ : N.IsMaximalZigZagTrail Z) :
    (N.IsCrown Z ∨ N.IsNFence Z ∨ N.IsMFence Z ∨ N.IsWFence Z) ∧
      ¬ (N.IsCrown Z ∧ N.IsNFence Z) ∧ ¬ (N.IsCrown Z ∧ N.IsMFence Z) ∧
      ¬ (N.IsCrown Z ∧ N.IsWFence Z) ∧ ¬ (N.IsNFence Z ∧ N.IsMFence Z) ∧
      ¬ (N.IsNFence Z ∧ N.IsWFence Z) ∧ ¬ (N.IsMFence Z ∧ N.IsWFence Z) :=
  ⟨hZ.isCrown_or_isNFence_or_isMFence_or_isWFence, fun h => h.2.2.1 h.1, fun h => h.2.2.1 h.1,
    fun h => h.2.2.1 h.1, fun h => (Nat.not_even_iff_odd.2 h.1.2.2) h.2.2.2.1,
    fun h => (Nat.not_even_iff_odd.2 h.1.2.2) h.2.2.2.1, N.not_isMFence_and_isWFence Z⟩

end RootedBinaryPhyloNetwork

/-! ### The families of subsets of arcs of Hayamizu's equation (1) -/

/-- The positions (counted from `0`) selected by the words `⟨(10)^{m/2}⟩` and `⟨(01)^{m/2}⟩` of
length `m` (`1` selects the arc in that position of a trail `a₁, …, a_m`): the even positions
and the odd positions. These are the sets of the family `S(Z)` of a crown with `m` arcs
(Hayamizu, equation (1)). -/
def crownPatterns (m : ℕ) : Finset (Finset (Fin m)) :=
  {Finset.univ.filter fun j : Fin m => Even (j : ℕ),
    Finset.univ.filter fun j : Fin m => Odd (j : ℕ)}

/-- The positions selected by the word `⟨1(01)^{(m-1)/2}⟩` of length `m`, the even positions: the
family `S(Z)` of an N-fence with `m` (odd) arcs (Hayamizu, equation (1)). -/
def nFencePatterns (m : ℕ) : Finset (Finset (Fin m)) :=
  {Finset.univ.filter fun j : Fin m => Even (j : ℕ)}

/-- The positions selected by the word `⟨1(01)^p(10)^q 1⟩` of length `m = 2p + 2q + 2`: the even
positions up to `2p` and the odd positions after `2p`. -/
def mFencePattern (m p : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m =>
    ((j : ℕ) ≤ 2 * p ∧ Even (j : ℕ)) ∨ (2 * p < (j : ℕ) ∧ Odd (j : ℕ))

/-- The family `S(Z)` of an M-fence with `m` (even) arcs: the words `⟨1(01)^p(10)^q 1⟩` with
`p + q = (m - 2) / 2`, that is `p < m / 2` (Hayamizu, equation (1)). -/
def mFencePatterns (m : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.range (m / 2)).image (mFencePattern m)

/-- The family of a crown has two members. -/
theorem card_crownPatterns {m : ℕ} (hm : 0 < m) : (crownPatterns m).card = 2 := by
  unfold crownPatterns
  rw [Finset.card_pair]
  intro h
  have h0 : (⟨0, hm⟩ : Fin m) ∈ Finset.univ.filter fun j : Fin m => Even (j : ℕ) := by simp
  rw [h] at h0
  simp at h0

/-- The family of an N-fence has one member. -/
theorem card_nFencePatterns (m : ℕ) : (nFencePatterns m).card = 1 :=
  Finset.card_singleton _

/-- The family of an M-fence with `m` arcs has `m / 2` members: the patterns for different `p`
differ at position `2 p + 1`. -/
theorem card_mFencePatterns (m : ℕ) : (mFencePatterns m).card = m / 2 := by
  unfold mFencePatterns
  rw [Finset.card_image_of_injOn, Finset.card_range]
  have key : ∀ p p' : ℕ, p < p' → p' < m / 2 → mFencePattern m p ≠ mFencePattern m p' := by
    intro p p' hpp' hp' h
    have hlt : 2 * p + 1 < m := by omega
    have hmem : (⟨2 * p + 1, hlt⟩ : Fin m) ∈ mFencePattern m p := by
      simp only [mFencePattern, Finset.mem_filter, Finset.mem_univ, true_and]
      right
      exact ⟨by omega, ⟨p, by omega⟩⟩
    rw [h] at hmem
    simp only [mFencePattern, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨_, he⟩ | ⟨hlt', _⟩
    · obtain ⟨r, hr⟩ := he
      omega
    · omega
  intro p hp p' hp' h
  simp only [Finset.coe_range, Set.mem_Iio] at hp hp'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key p p' hlt hp' h
  · exact key p' p hgt hp h.symm

namespace RootedBinaryPhyloNetwork

variable {X V : Type*} [Finite V] (N : RootedBinaryPhyloNetwork X V)

/-- The sets of arcs selected from a list without repetition by the position sets of a family `fam`
(`{l_j | j ∈ P}` for `P ∈ fam`) are as many as the position sets. -/
theorem ncard_arcSets {l : List N.Arc} (hl : l.Nodup) (fam : Finset (Finset (Fin l.length))) :
    {S : Set N.Arc | ∃ P ∈ fam, S = {a | ∃ j ∈ P, l.get j = a}}.ncard = fam.card := by
  have hinj : Function.Injective
      (fun P : Finset (Fin l.length) => ({a | ∃ j ∈ P, l.get j = a} : Set N.Arc)) := by
    intro P Q h
    have hget := List.nodup_iff_injective_get.1 hl
    ext j
    have key : ∀ (P Q : Finset (Fin l.length)),
        ({a | ∃ j ∈ P, l.get j = a} : Set N.Arc) = {a | ∃ j ∈ Q, l.get j = a} → j ∈ P → j ∈ Q := by
      intro P Q h hj
      obtain ⟨k, hk, hkj⟩ := (Set.ext_iff.1 h (l.get j)).1 ⟨j, hj, rfl⟩
      rwa [hget hkj] at hk
    exact ⟨key P Q h, key Q P h.symm⟩
  have himg : {S : Set N.Arc | ∃ P ∈ fam, S = {a | ∃ j ∈ P, l.get j = a}} =
      (fun P : Finset (Fin l.length) => ({a | ∃ j ∈ P, l.get j = a} : Set N.Arc)) '' ↑fam := by
    ext S
    simp [eq_comm]
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- A crown listed without repetition has `2` sets of arcs in its family `S(Z)`. -/
theorem ncard_arcSets_crownPatterns {l : List N.Arc} (hl : l.Nodup) (hm : l ≠ []) :
    {S : Set N.Arc | ∃ P ∈ crownPatterns l.length, S = {a | ∃ j ∈ P, l.get j = a}}.ncard = 2 := by
  rw [ncard_arcSets N hl, card_crownPatterns (List.length_pos_iff.2 hm)]

/-- An N-fence listed without repetition has `1` set of arcs in its family `S(Z)`. -/
theorem ncard_arcSets_nFencePatterns {l : List N.Arc} (hl : l.Nodup) :
    {S : Set N.Arc | ∃ P ∈ nFencePatterns l.length, S = {a | ∃ j ∈ P, l.get j = a}}.ncard = 1 := by
  rw [ncard_arcSets N hl, card_nFencePatterns]

/-- An M-fence listed without repetition has `m / 2` sets of arcs in its family `S(Z)`, `m` the
number of its arcs. -/
theorem ncard_arcSets_mFencePatterns {l : List N.Arc} (hl : l.Nodup) :
    {S : Set N.Arc | ∃ P ∈ mFencePatterns l.length, S = {a | ∃ j ∈ P, l.get j = a}}.ncard =
      l.length / 2 := by
  rw [ncard_arcSets N hl, card_mFencePatterns]

/-- The family `S(Z)` of **subsets of arcs of a maximal zig-zag trail `Z`** of Hayamizu's
equation (1): for `Z` listed as `a₁, …, a_m`, the sets of arcs `{a_{j+1} | j ∈ P}` for the position
sets `P` of the words of the family, `crownPatterns m` if `Z` is a crown, `nFencePatterns m` if it
is an N-fence and `mFencePatterns m` if it is an M-fence, for every listing of `Z` (the paper notes
that its sequence representation does not depend on the direction of the listing). It is empty
for a W-fence, and for a set that is not a maximal zig-zag trail. -/
def subdivisionFamily (Z : Set N.Arc) : Set (Set N.Arc) :=
  {S | ∃ (l : List N.Arc) (P : Finset (Fin l.length)), N.IsOrderedTrail l ∧ {a | a ∈ l} = Z ∧
    ((N.IsCrown Z ∧ P ∈ crownPatterns l.length) ∨ (N.IsNFence Z ∧ P ∈ nFencePatterns l.length) ∨
      (N.IsMFence Z ∧ P ∈ mFencePatterns l.length)) ∧
    S = {a | ∃ j ∈ P, l.get j = a}}

open Classical in
/-- The number `α(Z)` of Hayamizu's equation (3) for a maximal zig-zag trail `Z`: `2` for a crown,
`1` for an N-fence, `|A(Z)| / 2` for an M-fence and `0` for a W-fence. -/
noncomputable def trailCount (Z : Set N.Arc) : ℕ :=
  if N.IsCrown Z then 2 else if N.IsNFence Z then 1 else if N.IsMFence Z then Z.ncard / 2 else 0

end RootedBinaryPhyloNetwork

end Domains.Biology.Phylogenetics.TreeBasedNetworks
