/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.SymmDiff

/-!
# RF-optimal refinement adds all compatible bipartitions

For a phylogenetic tree `T` on the taxa `X` and a possibly non-binary phylogenetic tree `t` on
`R ⊆ X`, let `F` be the non-trivial bipartitions of the restriction `T|R` and `C₀` those
compatible with every bipartition of `t`. Then `C(t) ∪ C₀` is pairwise compatible and is the
split set of a tree `t'`, unique up to label-preserving isomorphism. A binary refinement of `t`
minimizes the Robinson–Foulds distance to `F` iff it contains `C₀`, iff it refines `t'`. Binary
refinements of `t'` exist and are all optimal, and the optimum is unique iff `t'` is binary.

## Main results

* `WantedExt.Biology.RFOptimalRefinementWanted.rfOptimalRefinement_iff_contains_compatibleSplits`:
  the statement above (TRACTION, Theorem 1 and Corollary 1).

## Proof outline

Seen from the leaf `a`, every vertex has a cluster, the taxa other than `a` beyond it. The
splits of a tree are its non-trivial clusters. The clusters form a hierarchy, and they determine
the tree up to isomorphism. Every hierarchy on the other taxa is the cluster set of a tree. This
adapts the binary-tree arguments of
`MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount` to vertices of any degree at
least three. Binary trees on `R` all have the same number of splits, so the distance from a
binary refinement `B` of `t` to `F` is decided by `|C(B) ∩ F|`. This is at most `|C₀|`, with
equality iff `C₀ ⊆ C(B)`. A vertex of degree at least four in `t'` has three children, and
merging two of them in two different ways gives two optimal binary trees with incompatible
splits.

## References

* S. Christensen, E. K. Molloy, P. Vachaspati, A. Yammanuru and T. Warnow, *Non-parametric
  correction of estimated gene trees using TRACTION*, Algorithms for Molecular Biology 15:1
  (2020), "TRACTION algorithm", Step 1, Theorem 1 and Corollary 1,
  https://doi.org/10.1186/s13015-019-0161-8.
-/

@[expose] public section

namespace WantedExt.Biology.RFOptimalRefinementWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

/-- A finite unrooted singly-labelled phylogenetic tree, with no degree-two vertices.
The labels are exactly the leaves; unresolved internal vertices may have degree above three. -/
structure PhyloTree (X : Type) : Type 1 where
  V : Type
  [fintype : Fintype V]
  G : SimpleGraph V
  [decRel : DecidableRel G.Adj]
  isTree : G.IsTree
  label : X ≃ {v : V // G.degree v = 1}
  internal_degree : ∀ v, G.degree v ≠ 1 → 3 ≤ G.degree v

attribute [instance] PhyloTree.fintype PhyloTree.decRel

/-- Binary trees have degree three at every internal vertex. -/
def PhyloTree.IsBinary {X : Type} (T : PhyloTree X) : Prop :=
  ∀ v, T.G.degree v ≠ 1 → T.G.degree v = 3

/-- Equality of labelled topologies, allowing a change of vertex names. -/
def PhyloTree.Iso {X : Type} (T U : PhyloTree X) : Prop :=
  ∃ e : T.G ≃g U.G, ∀ x, e (T.label x) = U.label x

/-- Both orientations of every edge bipartition, including pendant edges. -/
noncomputable def edgeSides {X : Type} [Fintype X] [DecidableEq X]
    (T : PhyloTree X) : Finset (Finset X) := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun e : T.V × T.V => T.G.Adj e.1 e.2).image
    fun e => Finset.univ.filter fun x =>
      T.G.dist (T.label x) e.2 < T.G.dist (T.label x) e.1

/-- The non-trivial bipartitions of the restriction to the taxa embedded by `ι`.
Each is stored by its side excluding `a`. Taking a finset image merges splits duplicated by
suppressing degree-two vertices in the minimal subtree spanning the retained leaves. -/
noncomputable def restrictedSplits {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (T : PhyloTree X) (ι : Y ↪ X) (a : Y) :
    Finset (Finset Y) := by
  classical
  exact ((edgeSides T).image fun A => Finset.univ.filter fun y => ι y ∈ A).filter
    fun A => a ∉ A ∧ 1 < A.card ∧ 1 < Aᶜ.card

/-- Non-trivial bipartitions, counted once, of a tree on its full leaf set. -/
noncomputable def splits {X : Type} [Fintype X] [DecidableEq X]
    (T : PhyloTree X) (a : X) : Finset (Finset X) :=
  restrictedSplits T (Function.Embedding.refl X) a

/-- Refinement preserves every non-trivial bipartition of the original tree. -/
noncomputable def Refines {X : Type} [Fintype X] [DecidableEq X]
    (a : X) (B t : PhyloTree X) : Prop :=
  splits t a ⊆ splits B a

/-- For two finite split sets, the Robinson–Foulds distance is the number of splits that belong
to exactly one of them. -/
def rfDistance {X : Type} [DecidableEq X] (F H : Finset (Finset X)) : ℕ :=
  (F ∆ H).card

/-- A binary refinement minimizing RF distance among all binary refinements of `t`. -/
noncomputable def IsOptimal {X : Type} [Fintype X] [DecidableEq X]
    (a : X) (t : PhyloTree X) (F : Finset (Finset X)) (B : PhyloTree X) : Prop :=
  B.IsBinary ∧ Refines a B t ∧
    ∀ D : PhyloTree X, D.IsBinary → Refines a D t →
      rfDistance (splits B a) F ≤ rfDistance (splits D a) F

/-- The target bipartitions compatible with every bipartition of the unresolved tree. -/
noncomputable def compatibleTargetSplits {X : Type} [Fintype X] [DecidableEq X]
    (a : X) (t : PhyloTree X) (F : Finset (Finset X)) : Finset (Finset X) := by
  classical
  exact F.filter fun A => ∀ D ∈ splits t a, Compatible A D

/-! ### Paths seen from a root -/

/-- `w` lies beyond `v` seen from `s`: `v` is on the path from `s` to `w`. -/
private def Beyond {V : Type} (G : SimpleGraph V) (s v w : V) : Prop :=
  G.dist s v + G.dist v w = G.dist s w

private theorem beyond_self {V : Type} (G : SimpleGraph V) (s v : V) : Beyond G s v v := by
  simp [Beyond]

private theorem beyond_trans {V : Type} {G : SimpleGraph V} (hG : G.Connected) {s u v w : V}
    (h₁ : Beyond G s u v) (h₂ : Beyond G s v w) : Beyond G s u w := by
  unfold Beyond at *
  have := hG.dist_triangle (u := u) (v := v) (w := w)
  have := hG.dist_triangle (u := s) (v := u) (w := w)
  omega

private theorem parent_unique {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {s v p₁ p₂ : V}
    (h₁ : G.Adj v p₁) (h₂ : G.Adj v p₂) (hd₁ : G.dist s p₁ + 1 = G.dist s v)
    (hd₂ : G.dist s p₂ + 1 = G.dist s v) : p₁ = p₂ := by
  classical
  obtain ⟨q, hq, hql⟩ := hG.connected.exists_path_of_dist s v
  have key : ∀ p, G.Adj v p → G.dist s p + 1 = G.dist s v → p = q.penultimate := by
    intro p hp hd
    obtain ⟨r, hr, hrl⟩ := hG.connected.exists_path_of_dist s p
    have hv : v ∉ r.support := by
      intro hm
      have := SimpleGraph.dist_le (r.takeUntil v hm)
      have := r.length_takeUntil_le_length hm
      omega
    exact hG.isAcyclic.eq_penultimate_of_adj_end hq hp
      (hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hr hp hv)
  rw [key _ h₁ hd₁, key _ h₂ hd₂]

private theorem exists_child_toward {V : Type} {G : SimpleGraph V} (hG : G.Connected)
    {s v w : V} (h : Beyond G s v w) (hne : v ≠ w) :
    ∃ c, G.Adj v c ∧ G.dist s c = G.dist s v + 1 ∧ Beyond G s c w := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v w
  cases q with
  | nil => exact absurd rfl hne
  | @cons _ c _ hc q' =>
    refine ⟨c, hc, ?_⟩
    unfold Beyond at *
    have h1 := SimpleGraph.dist_le q'
    have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hc
    have h3 := hG.dist_triangle (u := s) (v := v) (w := c)
    have h4 := hG.dist_triangle (u := s) (v := c) (w := w)
    simp only [SimpleGraph.Walk.length_cons] at hq
    omega

private theorem ancestor_unique {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {s w : V} :
    ∀ n x y, G.dist x w = n → Beyond G s x w → Beyond G s y w →
      G.dist s x = G.dist s y → x = y := by
  intro n
  induction n with
  | zero =>
    intro x y hn hx hy hd
    have hxw : x = w := (hG.connected.dist_eq_zero_iff).mp hn
    subst hxw
    unfold Beyond at hy
    have : G.dist y x = 0 := by omega
    exact ((hG.connected.dist_eq_zero_iff).mp this).symm
  | succ n ih =>
    intro x y hn hx hy hd
    have hxw : x ≠ w := fun h => by subst h; simp at hn
    have hyw : y ≠ w := by
      intro h; subst h
      unfold Beyond at hx
      omega
    obtain ⟨cx, hax, hdx, hbx⟩ := exists_child_toward hG.connected hx hxw
    obtain ⟨cy, hay, hdy, hby⟩ := exists_child_toward hG.connected hy hyw
    have hcxn : G.dist cx w = n := by unfold Beyond at hx hbx; omega
    have hc : cx = cy := ih cx cy hcxn hbx hby (by omega)
    subst hc
    exact parent_unique (s := s) hG hax.symm hay.symm (by omega) (by omega)

private theorem beyond_of_adj_succ {V : Type} {G : SimpleGraph V} {s u v : V} (h : G.Adj u v)
    (hd : G.dist s v = G.dist s u + 1) : Beyond G s u v := by
  unfold Beyond
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
  omega

private theorem exists_ancestor {V : Type} {G : SimpleGraph V} (hG : G.Connected) (s : V) :
    ∀ n y, G.dist s y = n → ∀ k ≤ n, ∃ z, G.dist s z = k ∧ Beyond G s z y := by
  intro n
  induction n with
  | zero => intro y hy k hk; exact ⟨y, by omega, beyond_self G s y⟩
  | succ n ih =>
    intro y hy k hk
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · have hys : y ≠ s := by rintro rfl; simp at hy
      obtain ⟨p, hp, hdp⟩ := SimpleGraph.exists_parent hG hys
      obtain ⟨z, hz, hzb⟩ := ih p (by omega) k (by omega)
      exact ⟨z, hz, beyond_trans hG hzb (beyond_of_adj_succ hp.symm hdp.symm)⟩
    · exact ⟨y, by omega, beyond_self G s y⟩

private theorem beyond_chain {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {s x y w : V}
    (hx : Beyond G s x w) (hy : Beyond G s y w) (hd : G.dist s x ≤ G.dist s y) :
    Beyond G s x y := by
  obtain ⟨z, hz, hzy⟩ := exists_ancestor hG.connected s _ y rfl _ hd
  have := ancestor_unique hG _ z x rfl (beyond_trans hG.connected hzy hy) hx hz
  subst this
  exact hzy

private theorem adj_unique_of_degree_one {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u w : V} (hv : G.degree v = 1) (hu : G.Adj v u) (hw : G.Adj v w) :
    u = w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hv
  obtain ⟨z, hz⟩ := hv
  have hu' : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hu
  have hw' : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hw
  rw [hz, Finset.mem_singleton] at hu' hw'
  rw [hu', hw']

/-- A leaf other than the root has no child. -/
private theorem no_child_of_leaf {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s v c : V} (hv : G.degree v = 1) (hvs : v ≠ s)
    (hc : G.Adj v c) (hd : G.dist s c = G.dist s v + 1) : False := by
  obtain ⟨p, hp, hdp⟩ := SimpleGraph.exists_parent hG.connected hvs
  have := adj_unique_of_degree_one hv hc hp
  subst this
  omega

/-- The neighbours of a non-root vertex other than its parent are its children. -/
private theorem children_card {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s v : V} (hvs : v ≠ s) :
    ∃ p, G.Adj v p ∧ G.dist s p + 1 = G.dist s v ∧
      ((G.neighborFinset v).erase p).card + 1 = G.degree v ∧
      ∀ c ∈ (G.neighborFinset v).erase p, G.Adj v c ∧ G.dist s c = G.dist s v + 1 := by
  obtain ⟨p, hp, hdp⟩ := SimpleGraph.exists_parent hG.connected hvs
  have hpm : p ∈ G.neighborFinset v := (G.mem_neighborFinset v p).mpr hp
  refine ⟨p, hp, hdp, ?_, fun c hc => ?_⟩
  · rw [Finset.card_erase_add_one hpm, SimpleGraph.card_neighborFinset_eq_degree]
  · rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hc
    refine ⟨hc.2, ?_⟩
    rcases hG.dist_eq_dist_add_one_of_adj s hc.2 with h | h
    · exact absurd (parent_unique hG hc.2 hp h.symm hdp) hc.1
    · exact h

/-- A non-root vertex of degree at least three has two distinct children. -/
private theorem two_children {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s v : V} (hv : 3 ≤ G.degree v) (hvs : v ≠ s) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ G.Adj v c₁ ∧ G.Adj v c₂ ∧ G.dist s c₁ = G.dist s v + 1 ∧
      G.dist s c₂ = G.dist s v + 1 := by
  classical
  obtain ⟨p, -, -, hcard, hch⟩ := children_card hG hvs
  obtain ⟨c₁, h₁, c₂, h₂, hne⟩ :=
    (Finset.one_lt_card (s := (G.neighborFinset v).erase p)).mp (by omega)
  exact ⟨c₁, c₂, hne, (hch c₁ h₁).1, (hch c₂ h₂).1, (hch c₁ h₁).2, (hch c₂ h₂).2⟩

/-- Two distinct children of one vertex have nothing beyond them in common. -/
private theorem children_disjoint {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    {s v c₁ c₂ w : V} (hne : c₁ ≠ c₂) (hd₁ : G.dist s c₁ = G.dist s v + 1)
    (hd₂ : G.dist s c₂ = G.dist s v + 1) (h₁ : Beyond G s c₁ w) (h₂ : Beyond G s c₂ w) :
    False :=
  hne (ancestor_unique hG _ c₁ c₂ rfl h₁ h₂ (hd₁.trans hd₂.symm))

/-! ### Clusters of a phylogenetic tree seen from a leaf -/

/-- The cluster of `v` seen from the leaf `a`: the taxa other than `a` beyond `v`. -/
private noncomputable def cluster {X : Type} [Fintype X] [DecidableEq X] (T : PhyloTree X)
    (a : X) (v : T.V) : Finset X :=
  Finset.univ.filter fun x => x ≠ a ∧
    T.G.dist (T.label a) v + T.G.dist v (T.label x) = T.G.dist (T.label a) (T.label x)

/-- All clusters seen from the leaf `a`. -/
private noncomputable def clusterSet {X : Type} [Fintype X] [DecidableEq X] (T : PhyloTree X)
    (a : X) : Finset (Finset X) :=
  Finset.univ.image (cluster T a)

section Clusters

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem cluster_mem (T : PhyloTree X) (a : X) (v : T.V) (x : X) :
    x ∈ cluster T a v ↔ x ≠ a ∧ Beyond T.G (T.label a) v (T.label x) := by
  simp [cluster, Beyond]

private theorem mem_clusterSet {T : PhyloTree X} {a : X} {C : Finset X} :
    C ∈ clusterSet T a ↔ ∃ v, cluster T a v = C := by
  simp [clusterSet]

private theorem notMem_cluster (T : PhyloTree X) (a : X) (v : T.V) : a ∉ cluster T a v := by
  simp [cluster_mem]

omit [Fintype X] [DecidableEq X] in
private theorem degree_label (T : PhyloTree X) (x : X) : T.G.degree (T.label x) = 1 :=
  (T.label x).2

omit [Fintype X] [DecidableEq X] in
private theorem label_ne_root (T : PhyloTree X) {a x : X} (hx : x ≠ a) :
    (T.label x : T.V) ≠ T.label a := fun h => hx (T.label.injective (Subtype.ext h))

omit [Fintype X] [DecidableEq X] in
private theorem exists_label (T : PhyloTree X) {w : T.V} (hw : T.G.degree w = 1) :
    ∃ x, (T.label x : T.V) = w :=
  ⟨T.label.symm ⟨w, hw⟩, by simp⟩

private theorem cluster_root (T : PhyloTree X) (a : X) :
    cluster T a (T.label a) = Finset.univ.erase a := by
  ext x
  simp [cluster_mem, Beyond]

omit [Fintype X] [DecidableEq X] in
/-- Beyond every vertex other than the root lies another leaf. -/
private theorem exists_leaf_beyond (T : PhyloTree X) {s v : T.V} (hvs : v ≠ s) :
    ∃ w, T.G.degree w = 1 ∧ w ≠ s ∧ Beyond T.G s v w := by
  classical
  have hG := T.isTree
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (Beyond T.G s v))
    (T.G.dist s) ⟨v, by simp [beyond_self]⟩
  rw [Finset.mem_filter] at hw
  have hds : 0 < T.G.dist s v := hG.connected.pos_dist_of_ne (Ne.symm hvs)
  have hws : w ≠ s := by
    rintro rfl
    have h := hw.2
    unfold Beyond at h
    simp only [SimpleGraph.dist_self] at h
    omega
  refine ⟨w, ?_, hws, hw.2⟩
  by_contra h1
  obtain ⟨c₁, -, -, ha₁, -, hd₁, -⟩ := two_children hG (T.internal_degree w h1) hws
  have := hmax c₁ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, beyond_trans hG.connected hw.2 (beyond_of_adj_succ ha₁ hd₁)⟩)
  omega

private theorem cluster_label (T : PhyloTree X) {a x : X} (hx : x ≠ a) :
    cluster T a (T.label x) = {x} := by
  ext y
  rw [cluster_mem, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hb⟩
    by_contra hyx
    have hne : (T.label x : T.V) ≠ T.label y := fun h =>
      hyx (T.label.injective (Subtype.ext h)).symm
    obtain ⟨c, hc, hdc, -⟩ := exists_child_toward T.isTree.connected hb hne
    exact no_child_of_leaf T.isTree (degree_label T x) (label_ne_root T hx) hc hdc
  · rintro rfl
    exact ⟨hx, beyond_self _ _ _⟩

/-- The neighbour of the root leaf has the full cluster. -/
private theorem exists_root_nbr (T : PhyloTree X) (a : X) :
    ∃ r, T.G.Adj (T.label a) r ∧ cluster T a r = Finset.univ.erase a := by
  have hdeg := degree_label T a
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨r, hr⟩ := hdeg
  have hra : T.G.Adj (T.label a) r := by
    rw [← SimpleGraph.mem_neighborFinset, hr]; exact Finset.mem_singleton_self r
  refine ⟨r, hra, ?_⟩
  ext x
  rw [cluster_mem, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true]
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, ?_⟩
    have hpos := T.isTree.connected.pos_dist_of_ne (label_ne_root T hx).symm
    obtain ⟨z, hz, hzb⟩ := exists_ancestor T.isTree.connected (T.label a) _ _ rfl 1 hpos
    have hza : T.G.Adj (T.label a) z := SimpleGraph.dist_eq_one_iff_adj.mp hz
    have : z = r := by
      have := (T.G.mem_neighborFinset _ z).mpr hza
      rw [hr, Finset.mem_singleton] at this
      exact this
    exact this ▸ hzb

private theorem cluster_nonempty (T : PhyloTree X) (a : X) {v : T.V} (hv : v ≠ T.label a) :
    (cluster T a v).Nonempty := by
  obtain ⟨u, hu1, hus, hub⟩ := exists_leaf_beyond T hv
  obtain ⟨x, rfl⟩ := exists_label T hu1
  exact ⟨x, (cluster_mem T a v x).mpr ⟨fun h => hus (by rw [h]), hub⟩⟩

private theorem univ_erase_nonempty (T : PhyloTree X) (a : X) :
    (Finset.univ.erase a).Nonempty := by
  obtain ⟨r, hra, hr⟩ := exists_root_nbr T a
  rw [← hr]
  exact cluster_nonempty T a hra.ne.symm

private theorem cluster_mono (T : PhyloTree X) (a : X) {u v : T.V}
    (h : Beyond T.G (T.label a) u v) : cluster T a v ⊆ cluster T a u := by
  intro y hy
  rw [cluster_mem] at hy ⊢
  exact ⟨hy.1, beyond_trans T.isTree.connected h hy.2⟩

/-- Two vertices whose clusters meet are comparable. -/
private theorem beyond_of_meet (T : PhyloTree X) (a : X) {u v : T.V} {x : X}
    (hu : x ∈ cluster T a u) (hv : x ∈ cluster T a v)
    (hd : T.G.dist (T.label a) u ≤ T.G.dist (T.label a) v) :
    Beyond T.G (T.label a) u v := by
  rw [cluster_mem] at hu hv
  exact beyond_chain T.isTree hu.2 hv.2 hd

private theorem exists_cluster_ne_root (T : PhyloTree X) (a : X) (v : T.V) :
    ∃ w : T.V, w ≠ T.label a ∧ cluster T a w = cluster T a v := by
  obtain ⟨r, hra, hr⟩ := exists_root_nbr T a
  by_cases hv : v = T.label a
  · exact ⟨r, hra.ne.symm, by rw [hr, hv, cluster_root]⟩
  · exact ⟨v, hv, rfl⟩

private theorem clusterSet_nonempty {T : PhyloTree X} {a : X} {C : Finset X}
    (hC : C ∈ clusterSet T a) : C.Nonempty := by
  obtain ⟨v, rfl⟩ := mem_clusterSet.mp hC
  obtain ⟨w, hws, hw⟩ := exists_cluster_ne_root T a v
  exact hw ▸ cluster_nonempty T a hws

private theorem notMem_of_mem_clusterSet {T : PhyloTree X} {a : X} {C : Finset X}
    (hC : C ∈ clusterSet T a) : a ∉ C := by
  obtain ⟨v, rfl⟩ := mem_clusterSet.mp hC
  exact notMem_cluster T a v

/-- Clusters are nested or disjoint. -/
private theorem cluster_laminar (T : PhyloTree X) (a : X) (u v : T.V) :
    cluster T a u ⊆ cluster T a v ∨ cluster T a v ⊆ cluster T a u ∨
      Disjoint (cluster T a u) (cluster T a v) := by
  by_cases hcommon : ∃ x, x ∈ cluster T a u ∧ x ∈ cluster T a v
  · obtain ⟨x, hxu, hxv⟩ := hcommon
    rcases le_total (T.G.dist (T.label a) u) (T.G.dist (T.label a) v) with hd | hd
    · exact Or.inr (Or.inl (cluster_mono T a (beyond_of_meet T a hxu hxv hd)))
    · exact Or.inl (cluster_mono T a (beyond_of_meet T a hxv hxu hd))
  · right; right
    rw [Finset.disjoint_left]
    exact fun x hxu hxv => hcommon ⟨x, hxu, hxv⟩

/-- The cluster of a child is a proper subset of the cluster of its parent. -/
private theorem cluster_child_ne (T : PhyloTree X) (a : X) {u c : T.V} (hus : u ≠ T.label a)
    (hc : T.G.Adj u c) (hd : T.G.dist (T.label a) c = T.G.dist (T.label a) u + 1) :
    cluster T a c ≠ cluster T a u := by
  have hG := T.isTree
  have hu3 : 3 ≤ T.G.degree u := T.internal_degree u fun h1 =>
    no_child_of_leaf hG h1 hus hc hd
  obtain ⟨c₁, c₂, hne, ha₁, ha₂, hd₁, hd₂⟩ := two_children hG hu3 hus
  have hcs : ∀ {w}, T.G.dist (T.label a) w = T.G.dist (T.label a) u + 1 → w ≠ T.label a := by
    intro w hw h; rw [h, SimpleGraph.dist_self] at hw; omega
  obtain ⟨c', hc'ne, ha', hd'⟩ : ∃ c', c' ≠ c ∧ T.G.Adj u c' ∧
      T.G.dist (T.label a) c' = T.G.dist (T.label a) u + 1 := by
    by_cases h : c₁ = c
    · exact ⟨c₂, fun e => hne (h.trans e.symm), ha₂, hd₂⟩
    · exact ⟨c₁, h, ha₁, hd₁⟩
  intro heq
  obtain ⟨x, hx⟩ := cluster_nonempty T a (hcs hd')
  have hxu : x ∈ cluster T a u := cluster_mono T a (beyond_of_adj_succ ha' hd') hx
  rw [← heq] at hxu
  rw [cluster_mem] at hx hxu
  exact hc'ne (ancestor_unique hG _ c' c rfl hx.2 hxu.2 (hd'.trans hd.symm))

/-- On the vertices other than the root, the cluster determines the vertex. -/
private theorem cluster_injective (T : PhyloTree X) (a : X) {u v : T.V} (hu : u ≠ T.label a)
    (hv : v ≠ T.label a) (h : cluster T a u = cluster T a v) : u = v := by
  wlog hd : T.G.dist (T.label a) u ≤ T.G.dist (T.label a) v generalizing u v
  · exact (this hv hu h.symm (by omega)).symm
  obtain ⟨x, hx⟩ := cluster_nonempty T a hu
  have huv := beyond_of_meet T a hx (h ▸ hx) hd
  by_contra hne
  obtain ⟨c, hc, hdc, hcb⟩ := exists_child_toward T.isTree.connected huv hne
  have h1 := cluster_mono T a hcb
  have h2 := cluster_mono T a (beyond_of_adj_succ hc hdc)
  exact cluster_child_ne T a hu hc hdc (le_antisymm h2 (h ▸ h1))

/-- No cluster lies strictly between the clusters of a parent and a child. -/
private theorem no_cluster_between (T : PhyloTree X) (a : X) {u v w : T.V}
    (hv : v ≠ T.label a) (hd : T.G.dist (T.label a) v = T.G.dist (T.label a) u + 1)
    (h₁ : cluster T a v ⊆ cluster T a w) (h₂ : cluster T a w ⊆ cluster T a u)
    (h₁' : cluster T a v ≠ cluster T a w) (h₂' : cluster T a w ≠ cluster T a u) : False := by
  obtain ⟨x, hx⟩ := cluster_nonempty T a hv
  rcases Nat.lt_or_ge (T.G.dist (T.label a) w) (T.G.dist (T.label a) v) with hvw | hvw
  · rcases Nat.lt_or_ge (T.G.dist (T.label a) u) (T.G.dist (T.label a) w) with hwu | hwu
    · omega
    · exact h₂' (le_antisymm h₂
        (cluster_mono T a (beyond_of_meet T a (h₁ hx) (h₂ (h₁ hx)) hwu)))
  · exact h₁' (le_antisymm h₁ (cluster_mono T a (beyond_of_meet T a hx (h₁ hx) hvw)))

end Clusters

/-! ### Trees with the same clusters are isomorphic -/

section Iso

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem exists_match (T T' : PhyloTree X) (a : X)
    (h : clusterSet T a = clusterSet T' a) (v : T.V) :
    ∃ w : T'.V, w ≠ T'.label a ∧ cluster T' a w = cluster T a v := by
  have : cluster T a v ∈ clusterSet T' a := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v)
  obtain ⟨w₀, -, hw₀⟩ := Finset.mem_image.mp this
  obtain ⟨w, hw, hw'⟩ := exists_cluster_ne_root T' a w₀
  exact ⟨w, hw, hw'.trans hw₀⟩

/-- The vertex of `T'` with the same cluster as the vertex `v` of `T`. -/
private noncomputable def matchVertex (T T' : PhyloTree X) (a : X)
    (h : clusterSet T a = clusterSet T' a) (v : T.V) : T'.V := by
  classical
  exact if v = T.label a then T'.label a else Classical.choose (exists_match T T' a h v)

private theorem matchVertex_spec (T T' : PhyloTree X) (a : X)
    (h : clusterSet T a = clusterSet T' a) (v : T.V) :
    cluster T' a (matchVertex T T' a h v) = cluster T a v ∧
      (matchVertex T T' a h v = T'.label a ↔ v = T.label a) := by
  classical
  unfold matchVertex
  by_cases hv : v = T.label a
  · simp [hv, cluster_root]
  · simp only [hv, ↓reduceIte, iff_false]
    have := Classical.choose_spec (exists_match T T' a h v)
    exact ⟨this.2, this.1⟩

private theorem matchVertex_matchVertex (T T' : PhyloTree X) (a : X)
    (h : clusterSet T a = clusterSet T' a) (v : T.V) :
    matchVertex T' T a h.symm (matchVertex T T' a h v) = v := by
  obtain ⟨h1, h2⟩ := matchVertex_spec T T' a h v
  obtain ⟨h3, h4⟩ := matchVertex_spec T' T a h.symm (matchVertex T T' a h v)
  by_cases hv : v = T.label a
  · exact h4.mpr (h2.mpr hv) |>.trans hv.symm
  · exact cluster_injective T a (fun h' => hv (h2.mp (h4.mp h'))) hv (h3.trans h1)

private theorem matchVertex_adj (T T' : PhyloTree X) (a : X)
    (h : clusterSet T a = clusterSet T' a) {u v : T.V} (huv : T.G.Adj u v) :
    T'.G.Adj (matchVertex T T' a h u) (matchVertex T T' a h v) := by
  have hG := T.isTree
  have hG' := T'.isTree
  have hroot : ∀ {v : T.V}, T.G.Adj (T.label a) v →
      T'.G.Adj (matchVertex T T' a h (T.label a)) (matchVertex T T' a h v) := by
    intro v hv
    obtain ⟨r, hra, hr⟩ := exists_root_nbr T a
    obtain ⟨r', hra', hr'⟩ := exists_root_nbr T' a
    have hvr : v = r := adj_unique_of_degree_one (degree_label T a) hv hra
    subst hvr
    obtain ⟨h1, h2⟩ := matchVertex_spec T T' a h (T.label a)
    obtain ⟨h3, h4⟩ := matchVertex_spec T T' a h v
    rw [h2.mpr rfl]
    have hvs : matchVertex T T' a h v ≠ T'.label a := fun e => hra.ne.symm (h4.mp e)
    rwa [cluster_injective T' a hvs hra'.ne.symm (h3.trans (hr.trans hr'.symm))]
  by_cases hu : u = T.label a
  · subst hu; exact hroot huv
  by_cases hv : v = T.label a
  · subst hv; exact (hroot huv.symm).symm
  wlog hd : T.G.dist (T.label a) v = T.G.dist (T.label a) u + 1 generalizing u v
  · have hd' : T.G.dist (T.label a) u = T.G.dist (T.label a) v + 1 := by
      rcases hG.dist_eq_dist_add_one_of_adj (T.label a) huv with h' | h'
      · exact h'
      · exact absurd h' hd
    exact (this huv.symm hv hu hd').symm
  obtain ⟨hcu, hu'⟩ := matchVertex_spec T T' a h u
  obtain ⟨hcv, hv'⟩ := matchVertex_spec T T' a h v
  set u' := matchVertex T T' a h u
  set v' := matchVertex T T' a h v
  have hu's : u' ≠ T'.label a := fun e => hu (hu'.mp e)
  have hv's : v' ≠ T'.label a := fun e => hv (hv'.mp e)
  have hsub : cluster T a v ⊆ cluster T a u := cluster_mono T a (beyond_of_adj_succ huv hd)
  have hne : cluster T a v ≠ cluster T a u := cluster_child_ne T a hu huv hd
  obtain ⟨x, hx⟩ := cluster_nonempty T a hv
  have hb : Beyond T'.G (T'.label a) u' v' := by
    rcases le_total (T'.G.dist (T'.label a) u') (T'.G.dist (T'.label a) v') with h' | h'
    · exact beyond_of_meet T' a (hcu ▸ hsub hx) (hcv ▸ hx) h'
    · have := cluster_mono T' a (beyond_of_meet T' a (hcv ▸ hx) (hcu ▸ hsub hx) h')
      rw [hcu, hcv] at this
      exact absurd (le_antisymm hsub this) hne
  have hne' : u' ≠ v' := fun e => hne (by rw [← hcu, ← hcv, e])
  obtain ⟨c', hc', hdc', hcb'⟩ := exists_child_toward hG'.connected hb hne'
  by_cases hcv' : c' = v'
  · exact hcv' ▸ hc'
  exfalso
  have hc's : c' ≠ T'.label a := by
    intro e; rw [e, SimpleGraph.dist_self] at hdc'; omega
  have hmem : cluster T' a c' ∈ clusterSet T a :=
    h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨w₀, -, hw₀⟩ := Finset.mem_image.mp hmem
  obtain ⟨w, -, hw⟩ := exists_cluster_ne_root T a w₀
  rw [hw₀] at hw
  have h₁ : cluster T a v ⊆ cluster T a w := by rw [hw, ← hcv]; exact cluster_mono T' a hcb'
  have h₂ : cluster T a w ⊆ cluster T a u := by
    rw [hw, ← hcu]
    exact cluster_mono T' a (beyond_of_adj_succ hc' hdc')
  have h₁' : cluster T a v ≠ cluster T a w := by
    rw [hw, ← hcv]; exact fun e => hcv' (cluster_injective T' a hc's hv's e.symm)
  have h₂' : cluster T a w ≠ cluster T a u := by
    rw [hw, ← hcu]; exact cluster_child_ne T' a hu's hc' hdc'
  exact no_cluster_between T a hv hd h₁ h₂ h₁' h₂'

/-- Two trees with the same clusters seen from the leaf `a` are isomorphic. -/
private theorem iso_of_clusterSet_eq {T T' : PhyloTree X} (a : X)
    (h : clusterSet T a = clusterSet T' a) : T.Iso T' := by
  refine ⟨⟨⟨matchVertex T T' a h, matchVertex T' T a h.symm,
    matchVertex_matchVertex T T' a h, matchVertex_matchVertex T' T a h.symm⟩, ?_⟩, ?_⟩
  · intro u v
    constructor
    · intro huv
      have := matchVertex_adj T' T a h.symm huv
      simpa only [Equiv.coe_fn_mk, matchVertex_matchVertex] using this
    · exact matchVertex_adj T T' a h
  · intro x
    change matchVertex T T' a h (T.label x) = T'.label x
    by_cases hx : x = a
    · rw [hx]; exact (matchVertex_spec T T' a h _).2.mpr rfl
    · obtain ⟨h1, h2⟩ := matchVertex_spec T T' a h (T.label x)
      refine cluster_injective T' a (fun e => label_ne_root T hx (h2.mp e))
        (label_ne_root T' hx) ?_
      rw [h1, cluster_label T hx, cluster_label T' hx]

end Iso

/-! ### Splits as clusters -/

/-- A vertex on a walk splits its length into two parts, each at least a distance. -/
private theorem dist_add_dist_le_length {V : Type} {G : SimpleGraph V} {x y a : V}
    (q : G.Walk x y) (ha : a ∈ q.support) : G.dist x a + G.dist a y ≤ q.length := by
  classical
  have h := congrArg SimpleGraph.Walk.length (q.take_spec ha)
  rw [SimpleGraph.Walk.length_append] at h
  have h1 := SimpleGraph.dist_le (q.takeUntil a ha)
  have h2 := SimpleGraph.dist_le (q.dropUntil a ha)
  omega

/-- Crossing an edge: if `v` is farther than its neighbour `p` from `s` and closer than `p` to
`w`, then `v` lies on the path from `s` to `w`. -/
private theorem dist_add_dist_of_cross {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    {s w p v : V} (hpv : G.Adj p v) (hs : G.dist s v = G.dist s p + 1)
    (hw : G.dist w p = G.dist w v + 1) : G.dist s v + G.dist v w = G.dist s w := by
  obtain ⟨q₁, hq₁, hl₁⟩ := hG.connected.exists_path_of_dist s p
  obtain ⟨q₂, hq₂, hl₂⟩ := hG.connected.exists_path_of_dist v w
  have hpq₂ : p ∉ q₂.support := by
    intro hm
    have := dist_add_dist_le_length q₂ hm
    have e1 : G.dist p w = G.dist w p := SimpleGraph.dist_comm
    have e2 : G.dist v w = G.dist w v := SimpleGraph.dist_comm
    omega
  have hpath : (q₁.append (SimpleGraph.Walk.cons hpv q₂)).IsPath := by
    refine SimpleGraph.Walk.isPath_append_of_isPath hq₁ (hq₂.cons hpq₂)
      fun a ha ha' => ?_
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · rfl
    exfalso
    have h1 := dist_add_dist_le_length q₁ ha
    have h2 := dist_add_dist_le_length q₂ ha'
    have h3 := hG.connected.dist_triangle (u := s) (v := a) (w := v)
    have h4 := hG.connected.dist_triangle (u := w) (v := a) (w := p)
    have e1 : G.dist a v = G.dist v a := SimpleGraph.dist_comm
    have e2 : G.dist w a = G.dist a w := SimpleGraph.dist_comm
    have e3 : G.dist w v = G.dist v w := SimpleGraph.dist_comm
    omega
  obtain ⟨q, hq, hl⟩ := hG.connected.exists_path_of_dist s w
  have := congrArg (fun r : G.Path s w => r.1.length)
    ((hG.isAcyclic.subsingleton_path s w).elim ⟨_, hpath⟩ ⟨q, hq⟩)
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at this
  omega

section Splits

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem mem_edgeSides {T : PhyloTree X} {A : Finset X} :
    A ∈ edgeSides T ↔ ∃ p v, T.G.Adj p v ∧
      ∀ x, x ∈ A ↔ T.G.dist (T.label x) v < T.G.dist (T.label x) p := by
  classical
  simp only [edgeSides, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨p, v, hpv, rfl⟩
    exact ⟨p, v, hpv, fun x => by simp⟩
  · rintro ⟨p, v, hpv, hA⟩
    exact ⟨p, v, hpv, by ext x; simp [hA]⟩

/-- The cluster of a vertex `v` is the side of `v` of the edge to its parent `p`. -/
private theorem mem_cluster_iff_side (T : PhyloTree X) (a : X) {p v : T.V}
    (hpv : T.G.Adj p v) (hd : T.G.dist (T.label a) v = T.G.dist (T.label a) p + 1) (x : X) :
    x ∈ cluster T a v ↔ T.G.dist (T.label x) v < T.G.dist (T.label x) p := by
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hpv
  have e : T.G.dist (T.label x) v = T.G.dist v (T.label x) := SimpleGraph.dist_comm
  have e' : T.G.dist (T.label x) p = T.G.dist p (T.label x) := SimpleGraph.dist_comm
  constructor
  · rintro ⟨-, hb⟩
    have := T.isTree.connected.dist_triangle (u := (T.label a : T.V)) (v := p)
      (w := (T.label x : T.V))
    omega
  · intro hlt
    have hx : x ≠ a := by
      rintro rfl
      omega
    refine ⟨hx, ?_⟩
    rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label x) hpv with h | h
    · exact dist_add_dist_of_cross T.isTree hpv hd h
    · omega

/-- Every edge side is a cluster seen from `b` or the complement of one. -/
private theorem edgeSide_cases (T : PhyloTree X) (b : X) {A : Finset X}
    (hA : A ∈ edgeSides T) : ∃ w, A = cluster T b w ∨ A = (cluster T b w)ᶜ := by
  obtain ⟨p, v, hpv, hA⟩ := mem_edgeSides.mp hA
  rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label b) hpv with h | h
  · refine ⟨p, Or.inr ?_⟩
    ext x
    rw [hA, Finset.mem_compl, mem_cluster_iff_side T b hpv.symm h]
    rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label x) hpv with h' | h' <;> omega
  · exact ⟨v, Or.inl (by ext x; rw [hA, mem_cluster_iff_side T b hpv h])⟩

private theorem compatible_cluster (T : PhyloTree X) (a : X) (u v : T.V) :
    Compatible (cluster T a u) (cluster T a v) :=
  (compatible_iff_nested_or_disjoint (notMem_cluster T a u) (notMem_cluster T a v)).mpr
    (cluster_laminar T a u v)

/-- Any two edge sides of a tree are compatible. -/
private theorem compatible_of_mem_edgeSides (T : PhyloTree X) (b : X) {A B : Finset X}
    (hA : A ∈ edgeSides T) (hB : B ∈ edgeSides T) : Compatible A B := by
  obtain ⟨u, rfl | rfl⟩ := edgeSide_cases T b hA <;>
    obtain ⟨v, rfl | rfl⟩ := edgeSide_cases T b hB
  · exact compatible_cluster T b u v
  · exact compatible_compl_right.mpr (compatible_cluster T b u v)
  · exact compatible_compl_left.mpr (compatible_cluster T b u v)
  · exact compatible_compl_left.mpr (compatible_compl_right.mpr (compatible_cluster T b u v))

private theorem mem_restrictedSplits {Y : Type} [Fintype Y] [DecidableEq Y] {T : PhyloTree X}
    {ι : Y ↪ X} {a : Y} {A' : Finset Y} :
    A' ∈ restrictedSplits T ι a ↔ (∃ A ∈ edgeSides T, ∀ y, y ∈ A' ↔ ι y ∈ A) ∧
      a ∉ A' ∧ 1 < A'.card ∧ 1 < A'ᶜ.card := by
  classical
  unfold restrictedSplits
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, h⟩
    exact ⟨⟨A, hA, fun y => by simp⟩, h⟩
  · rintro ⟨⟨A, hA, hA'⟩, h⟩
    exact ⟨⟨A, hA, by ext y; simp [hA']⟩, h⟩

/-- Restricting compatible splits along a map keeps them compatible. -/
private theorem compatible_restrict {Y : Type} [Fintype Y] [DecidableEq Y] (f : Y → X)
    {A B : Finset X} {A' B' : Finset Y} (hA : ∀ y, y ∈ A' ↔ f y ∈ A) (hB : ∀ y, y ∈ B' ↔ f y ∈ B)
    (h : Compatible A B) : Compatible A' B' := by
  unfold Compatible at *
  simp only [Finset.disjoint_left, Finset.mem_compl, hA, hB] at *
  rcases h with h | h | h | h
  · exact Or.inl fun y hy => h hy
  · exact Or.inr (Or.inl fun y hy => h hy)
  · exact Or.inr (Or.inr (Or.inl fun y hy => h hy))
  · exact Or.inr (Or.inr (Or.inr fun y hy => h hy))

private theorem card_compl_univ_erase (a : X) : (Finset.univ.erase a)ᶜ.card = 1 := by
  rw [Finset.card_compl, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

/-- The splits of a tree are its non-trivial clusters seen from `a`. -/
private theorem mem_splits {T : PhyloTree X} {a : X} {A : Finset X} :
    A ∈ splits T a ↔ A ∈ clusterSet T a ∧ 1 < A.card ∧ 1 < Aᶜ.card := by
  unfold splits
  rw [mem_restrictedSplits]
  simp only [Function.Embedding.refl_apply]
  constructor
  · rintro ⟨⟨B, hB, hAB⟩, ha, h⟩
    refine ⟨?_, h⟩
    obtain ⟨p, v, hpv, hB⟩ := mem_edgeSides.mp hB
    rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) hpv with hd | hd
    · exact absurd ((hAB a).mpr ((hB a).mpr (by omega))) ha
    · exact mem_clusterSet.mpr ⟨v, by ext x; rw [hAB, hB, mem_cluster_iff_side T a hpv hd]⟩
  · rintro ⟨hA, h⟩
    obtain ⟨v, rfl⟩ := mem_clusterSet.mp hA
    have hv : v ≠ T.label a := by
      rintro rfl
      rw [cluster_root, card_compl_univ_erase] at h
      omega
    obtain ⟨p, hvp, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hv
    exact ⟨⟨cluster T a v, mem_edgeSides.mpr ⟨p, v, hvp.symm,
      mem_cluster_iff_side T a hvp.symm hd.symm⟩, fun y => Iff.rfl⟩, notMem_cluster T a v, h⟩

/-- The trivial clusters: all taxa but `a`, and the singletons. -/
private def triv (a : X) : Finset (Finset X) :=
  insert (Finset.univ.erase a) ((Finset.univ.erase a).image ({·}))

private theorem nontrivial_iff {a : X} {A : Finset X} (ha : a ∉ A) (hne : A.Nonempty) :
    (1 < A.card ∧ 1 < Aᶜ.card) ↔ A ∉ triv a := by
  simp only [triv, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true, not_or, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun x _ hx => ?_⟩
    · rintro rfl
      rw [card_compl_univ_erase] at h2
      omega
    · rw [← hx, Finset.card_singleton] at h1
      omega
  · rintro ⟨h1, h2⟩
    have hsub : A ⊆ Finset.univ.erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hx), Finset.mem_univ x⟩
    refine ⟨?_, ?_⟩
    · by_contra hc
      obtain ⟨x, hx⟩ := (Finset.card_eq_one (s := A)).mp (by have := hne.card_pos; omega)
      exact h2 x (fun e => ha (e ▸ hx ▸ Finset.mem_singleton_self x)) hx.symm
    · by_contra hc
      have hcard := Finset.card_compl A
      apply h1
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      have := Finset.card_le_univ A
      omega

private theorem triv_subset (T : PhyloTree X) (a : X) : triv a ⊆ clusterSet T a := by
  intro C hC
  simp only [triv, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true] at hC
  rcases hC with rfl | ⟨x, hx, rfl⟩
  · exact mem_clusterSet.mpr ⟨_, cluster_root T a⟩
  · exact mem_clusterSet.mpr ⟨_, cluster_label T hx⟩

private theorem clusterSet_eq_union (T : PhyloTree X) (a : X) :
    clusterSet T a = splits T a ∪ triv a := by
  ext C
  rw [Finset.mem_union, mem_splits]
  constructor
  · intro hC
    by_cases ht : C ∈ triv a
    · exact Or.inr ht
    · exact Or.inl ⟨hC, (nontrivial_iff (notMem_of_mem_clusterSet hC)
        (clusterSet_nonempty hC)).mpr ht⟩
  · rintro (h | h)
    · exact h.1
    · exact triv_subset T a h

/-- Two trees with the same splits are isomorphic. -/
private theorem iso_of_splits_eq {T T' : PhyloTree X} {a : X} (h : splits T a = splits T' a) :
    T.Iso T' :=
  iso_of_clusterSet_eq a (by rw [clusterSet_eq_union, clusterSet_eq_union, h])

/-- Any two splits of one tree are compatible. -/
private theorem compatible_of_mem_splits {T : PhyloTree X} {a : X} {A B : Finset X}
    (hA : A ∈ splits T a) (hB : B ∈ splits T a) : Compatible A B := by
  obtain ⟨u, rfl⟩ := mem_clusterSet.mp (mem_splits.mp hA).1
  obtain ⟨v, rfl⟩ := mem_clusterSet.mp (mem_splits.mp hB).1
  exact compatible_cluster T a u v

end Splits

/-! ### The tree of a hierarchy -/

/-- The graph of a parent function: `v` is joined to `par v` for every `v ≠ ρ`. -/
private def parGraph {V : Type} (ρ : V) (par : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => u ≠ ρ ∧ par u = v

private theorem parGraph_adj {V : Type} {ρ : V} {par : V → V} {depth : V → ℕ}
    (hpar : ∀ v, v ≠ ρ → depth (par v) + 1 = depth v) {u v : V} :
    (parGraph ρ par).Adj u v ↔ (u ≠ ρ ∧ par u = v) ∨ (v ≠ ρ ∧ par v = u) := by
  rw [parGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hpar u h1; rw [h2] at this; omega
    · have := hpar u h1; rw [h2] at this; omega

private theorem parGraph_reachable {V : Type} {ρ : V} {par : V → V} {depth : V → ℕ}
    (hpar : ∀ v, v ≠ ρ → depth (par v) + 1 = depth v) :
    ∀ n v, depth v = n → (parGraph ρ par).Reachable ρ v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    by_cases h : v = ρ
    · rw [h]
    · have := hpar v h; omega
  | succ n ih =>
    intro v hv
    by_cases h : v = ρ
    · rw [h]
    · have hp := hpar v h
      exact (ih (par v) (by omega)).trans
        (SimpleGraph.Adj.reachable ((parGraph_adj hpar).mpr (Or.inr ⟨h, rfl⟩)))

private theorem parGraph_connected {V : Type} {ρ : V} {par : V → V} {depth : V → ℕ}
    (hpar : ∀ v, v ≠ ρ → depth (par v) + 1 = depth v) : (parGraph ρ par).Connected := by
  have h := fun v => parGraph_reachable hpar _ v rfl
  have : Nonempty V := ⟨ρ⟩
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

private theorem parGraph_dist {V : Type} {ρ : V} {par : V → V} {depth : V → ℕ}
    (h0 : depth ρ = 0) (hpar : ∀ v, v ≠ ρ → depth (par v) + 1 = depth v) (v : V) :
    (parGraph ρ par).dist ρ v = depth v := by
  have hlow : ∀ {u w : V} (p : (parGraph ρ par).Walk u w), depth w ≤ depth u + p.length := by
    intro u w p
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      simp only [SimpleGraph.Walk.length_cons]
      rcases (parGraph_adj hpar).mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hpar x h1; rw [h2] at this; omega
      · have := hpar y h1; rw [h2] at this; omega
  apply le_antisymm
  · have : ∀ n v, depth v = n → (parGraph ρ par).dist ρ v ≤ n := by
      intro n
      induction n with
      | zero =>
        intro v hv
        by_cases h : v = ρ
        · rw [h]; simp
        · have := hpar v h; omega
      | succ n ih =>
        intro v hv
        by_cases h : v = ρ
        · rw [h]; simp
        · have hp := hpar v h
          have hadj : (parGraph ρ par).Adj (par v) v :=
            (parGraph_adj hpar).mpr (Or.inr ⟨h, rfl⟩)
          have h1 := ih (par v) (by omega)
          have h2 := (parGraph_connected hpar).dist_triangle (u := ρ) (v := par v) (w := v)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h2
          omega
    exact this _ v rfl
  · obtain ⟨p, hp⟩ := (parGraph_connected hpar).exists_walk_length_eq_dist ρ v
    have := hlow p
    omega

private theorem parGraph_isTree {V : Type} [Finite V] {ρ : V} {par : V → V} {depth : V → ℕ}
    (hpar : ∀ v, v ≠ ρ → depth (par v) + 1 = depth v) : (parGraph ρ par).IsTree := by
  classical
  have := Fintype.ofFinite V
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨parGraph_connected hpar, ?_⟩
  let f : {v // v ≠ ρ} → (parGraph ρ par).edgeSet := fun v =>
    ⟨s(v.1, par v.1), (parGraph_adj hpar).mpr (Or.inl ⟨v.2, rfl⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      have h' := congrArg Subtype.val h
      simp only [f, Sym2.eq_iff] at h'
      rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have := hpar v hv; have := hpar w hw
        rw [← h1] at *; rw [h2] at *; omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
      rcases (parGraph_adj hpar).mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨u, h1⟩, Subtype.ext (by simp [f, h2])⟩
      · exact ⟨⟨v, h1⟩, Subtype.ext (by simp [f, h2, Sym2.eq_swap])⟩
  have hc : Fintype.card {v // v ≠ ρ} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, hc]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨ρ⟩
  omega

section Hierarchy

variable {X : Type} [DecidableEq X]

/-- The members of `H` strictly containing `C`. -/
private def upper (H : Finset (Finset X)) (C : Finset X) : Finset (Finset X) :=
  H.filter (C ⊂ ·)

/-- A member of `H` strictly containing `C` of least cardinality (or `C` if there is none). -/
private noncomputable def parentSet (H : Finset (Finset X)) (C : Finset X) : Finset X :=
  if h : (upper H C).Nonempty then Classical.choose (Finset.exists_min_image _ Finset.card h)
  else C

/-- `D` is a child of `C` in `H`: `D ⊂ C` and every member strictly containing `D` contains
`C`. -/
private def IsChild (H : Finset (Finset X)) (D C : Finset X) : Prop :=
  D ⊂ C ∧ ∀ E ∈ H, D ⊂ E → C ⊆ E

private theorem parentSet_spec {S : Finset X} {H : Finset (Finset X)} (hH : IsHierarchy S H)
    {C : Finset X} (hC : C ∈ H) (hCS : C ≠ S) :
    parentSet H C ∈ H ∧ IsChild H C (parentSet H C) := by
  obtain ⟨hS, hsub, -, hlam⟩ := hH
  have hne : (upper H C).Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.ssubset_iff_subset_ne.mpr ⟨(hsub C hC).2, hCS⟩⟩⟩
  have hP := Classical.choose_spec (Finset.exists_min_image _ Finset.card hne)
  simp only [parentSet, hne, ↓reduceDIte]
  set P := Classical.choose (Finset.exists_min_image _ Finset.card hne)
  obtain ⟨hPm, hmin⟩ := hP
  rw [upper, Finset.mem_filter] at hPm
  refine ⟨hPm.1, hPm.2, fun E hE hCE => ?_⟩
  obtain ⟨x, hx⟩ := (hsub C hC).1
  rcases hlam P hPm.1 E hE with h | h | h
  · exact h
  · by_cases hEP : E = P
    · exact hEP ▸ le_rfl
    · have := hmin E (Finset.mem_filter.mpr ⟨hE, hCE⟩)
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hEP⟩)
      omega
  · exact absurd (hCE.1 hx) (Finset.disjoint_left.mp h (hPm.2.1 hx))

private theorem parentSet_eq_of_isChild {S : Finset X} {H : Finset (Finset X)}
    (hH : IsHierarchy S H) {C D : Finset X} (hC : C ∈ H) (hD : D ∈ H) (h : IsChild H D C) :
    D ≠ S ∧ parentSet H D = C := by
  have hDS : D ≠ S := by
    rintro rfl
    exact lt_irrefl _ (h.1.trans_le (hH.2.1 C hC).2)
  obtain ⟨hPm, hPc⟩ := parentSet_spec hH hD hDS
  exact ⟨hDS, le_antisymm (hPc.2 C hC h.1) (h.2 _ hPm hPc.1)⟩

omit [DecidableEq X] in
/-- Every element of a non-singleton member lies in a child of it. -/
private theorem exists_child {S : Finset X} {H : Finset (Finset X)} (hH : IsHierarchy S H)
    {C : Finset X} (hC : C ∈ H) {x : X} (hx : x ∈ C) (hC1 : 1 < C.card) :
    ∃ D ∈ H, x ∈ D ∧ IsChild H D C := by
  classical
  obtain ⟨-, hsub, hsing, hlam⟩ := hH
  have hne : (H.filter fun E => x ∈ E ∧ E ⊂ C).Nonempty := by
    refine ⟨{x}, Finset.mem_filter.mpr ⟨hsing x ((hsub C hC).2 hx),
      Finset.mem_singleton_self x, ?_⟩⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
    rintro rfl
    simp at hC1
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter] at hD
  refine ⟨D, hD.1, hD.2.1, hD.2.2, fun E hE hDE => ?_⟩
  rcases hlam E hE C hC with h | h | h
  · by_cases hEC : E = C
    · exact hEC ▸ le_rfl
    · have := hmax E (Finset.mem_filter.mpr
        ⟨hE, hDE.1 hD.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨h, hEC⟩⟩)
      have := Finset.card_lt_card hDE
      omega
  · exact h
  · exact absurd hx (Finset.disjoint_left.mp h (hDE.1 hD.2.1))

omit [DecidableEq X] in
/-- A non-singleton member has two distinct children. -/
private theorem two_children_hier {S : Finset X} {H : Finset (Finset X)} (hH : IsHierarchy S H)
    {C : Finset X} (hC : C ∈ H) (hC1 : 1 < C.card) :
    ∃ D₁ ∈ H, ∃ D₂ ∈ H, D₁ ≠ D₂ ∧ IsChild H D₁ C ∧ IsChild H D₂ C := by
  obtain ⟨x, hx⟩ := (hH.2.1 C hC).1
  obtain ⟨D₁, hD₁, -, hc₁⟩ := exists_child hH hC hx hC1
  obtain ⟨y, hyC, hyD⟩ := Finset.exists_of_ssubset hc₁.1
  obtain ⟨D₂, hD₂, hyD₂, hc₂⟩ := exists_child hH hC hyC hC1
  exact ⟨D₁, hD₁, D₂, hD₂, fun e => hyD (e ▸ hyD₂), hc₁, hc₂⟩

/-- The parent in the tree of a hierarchy. -/
private noncomputable def hierPar {S : Finset X} {H : Finset (Finset X)}
    (hH : IsHierarchy S H) : Option {C // C ∈ H} → Option {C // C ∈ H}
  | none => none
  | some C => if h : C.1 = S then none else some ⟨parentSet H C.1, (parentSet_spec hH C.2 h).1⟩

/-- The depth in the tree of a hierarchy. -/
private def hierDepth (H : Finset (Finset X)) : Option {C // C ∈ H} → ℕ
  | none => 0
  | some C => (upper H C.1).card + 1

private theorem hierDepth_par {S : Finset X} {H : Finset (Finset X)} (hH : IsHierarchy S H) :
    ∀ v, v ≠ none → hierDepth H (hierPar hH v) + 1 = hierDepth H v := by
  rintro (_ | ⟨C, hC⟩) hv
  · exact absurd rfl hv
  by_cases hCS : C = S
  · subst hCS
    have : upper H C = ∅ := by
      ext E
      simp only [upper, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hE hlt => absurd (hlt.trans_le (hH.2.1 E hE).2) (lt_irrefl _)
    simp [hierPar, hierDepth, this]
  · obtain ⟨hPm, hPc⟩ := parentSet_spec hH hC hCS
    have hup : upper H C = insert (parentSet H C) (upper H (parentSet H C)) := by
      ext E
      simp only [upper, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hE, hlt⟩
        by_cases he : E = parentSet H C
        · exact Or.inl he
        · exact Or.inr ⟨hE, Finset.ssubset_iff_subset_ne.mpr ⟨hPc.2 E hE hlt, Ne.symm he⟩⟩
      · rintro (rfl | ⟨hE, hlt⟩)
        · exact ⟨hPm, hPc.1⟩
        · exact ⟨hE, hPc.1.trans hlt⟩
    have hnot : parentSet H C ∉ upper H (parentSet H C) := by
      simp [upper]
    simp only [hierPar, hCS, dite_false, hierDepth]
    rw [hup, Finset.card_insert_of_notMem hnot]

private theorem hierPar_some_eq_some {S : Finset X} {H : Finset (Finset X)}
    (hH : IsHierarchy S H) (C D : {C // C ∈ H}) :
    hierPar hH (some D) = some C ↔ IsChild H D.1 C.1 := by
  constructor
  · intro h
    by_cases hDS : D.1 = S
    · simp [hierPar, hDS] at h
    · simp only [hierPar, hDS, dite_false, Option.some.injEq] at h
      rw [← h]
      exact (parentSet_spec hH D.2 hDS).2
  · intro h
    obtain ⟨hDS, hP⟩ := parentSet_eq_of_isChild hH C.2 D.2 h
    simp only [hierPar, hDS, dite_false, Option.some.injEq]
    exact Subtype.ext hP

private theorem hierPar_some_eq_none {S : Finset X} {H : Finset (Finset X)}
    (hH : IsHierarchy S H) (D : {C // C ∈ H}) : hierPar hH (some D) = none ↔ D.1 = S := by
  by_cases hDS : D.1 = S <;> simp [hierPar, hDS]

private theorem parGraph_neighborFinset {V : Type} [Fintype V] [DecidableEq V] {ρ : V}
    {par : V → V} {depth : V → ℕ} (hpar : ∀ v, v ≠ ρ → depth (par v) + 1 = depth v)
    [DecidableRel (parGraph ρ par).Adj] (v : V) :
    (parGraph ρ par).neighborFinset v =
      (if v = ρ then ∅ else {par v}) ∪ Finset.univ.filter (fun w => w ≠ ρ ∧ par w = v) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, parGraph_adj hpar, Finset.mem_union, Finset.mem_filter]
  split_ifs with h <;> simp [h, eq_comm]

private theorem hier_degree_none {S : Finset X} {H : Finset (Finset X)} (hH : IsHierarchy S H)
    [DecidableRel (parGraph none (hierPar hH)).Adj] :
    (parGraph none (hierPar hH)).degree none = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    parGraph_neighborFinset (hierDepth_par hH), Finset.card_eq_one]
  refine ⟨some ⟨S, hH.1⟩, ?_⟩
  simp only [↓reduceIte, Finset.empty_union]
  ext w
  rcases w with _ | D
  · simp
  · simp [hierPar_some_eq_none, Subtype.ext_iff]

private theorem hier_degree_single {S : Finset X} {H : Finset (Finset X)} (hH : IsHierarchy S H)
    [DecidableRel (parGraph none (hierPar hH)).Adj] (C : {C // C ∈ H}) (h1 : C.1.card = 1) :
    (parGraph none (hierPar hH)).degree (some C) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    parGraph_neighborFinset (hierDepth_par hH)]
  simp only [reduceCtorEq, ↓reduceIte]
  have : Finset.univ.filter (fun w : Option {C // C ∈ H} => w ≠ none ∧
      hierPar hH w = some C) = ∅ := by
    ext w
    rcases w with _ | D
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro _ hD
      rw [hierPar_some_eq_some] at hD
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hDne := (hH.2.1 D.1 D.2).1
      have := hD.1
      rw [hx] at this
      exact absurd ((Finset.Nonempty.subset_singleton_iff hDne).mp this.1) this.ne
  rw [this, Finset.union_empty, Finset.card_singleton]

private theorem hier_degree_ge {S : Finset X} {H : Finset (Finset X)} (hH : IsHierarchy S H)
    [DecidableRel (parGraph none (hierPar hH)).Adj] (C : {C // C ∈ H}) (h1 : 1 < C.1.card) :
    3 ≤ (parGraph none (hierPar hH)).degree (some C) := by
  have hpar := hierDepth_par hH
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨D₁, hD₁, D₂, hD₂, hne, hc₁, hc₂⟩ := two_children_hier hH C.2 h1
  have hp₁ : hierPar hH (some ⟨D₁, hD₁⟩) = some C := (hierPar_some_eq_some hH C _).mpr hc₁
  have hp₂ : hierPar hH (some ⟨D₂, hD₂⟩) = some C := (hierPar_some_eq_some hH C _).mpr hc₂
  have hd₀ := hpar (some C) (Option.some_ne_none C)
  have hd₁ := hpar (some ⟨D₁, hD₁⟩) (Option.some_ne_none _)
  have hd₂ := hpar (some ⟨D₂, hD₂⟩) (Option.some_ne_none _)
  rw [hp₁] at hd₁
  rw [hp₂] at hd₂
  have m₀ : hierPar hH (some C) ∈ (parGraph none (hierPar hH)).neighborFinset (some C) :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((parGraph_adj hpar).mpr (Or.inl ⟨Option.some_ne_none C, rfl⟩))
  have m₁ : some ⟨D₁, hD₁⟩ ∈ (parGraph none (hierPar hH)).neighborFinset (some C) :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((parGraph_adj hpar).mpr (Or.inr ⟨Option.some_ne_none _, hp₁⟩))
  have m₂ : some ⟨D₂, hD₂⟩ ∈ (parGraph none (hierPar hH)).neighborFinset (some C) :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((parGraph_adj hpar).mpr (Or.inr ⟨Option.some_ne_none _, hp₂⟩))
  refine Finset.two_lt_card.mpr ⟨_, m₀, _, m₁, _, m₂, ?_, ?_, ?_⟩
  · intro he; rw [← he] at hd₁; omega
  · intro he; rw [← he] at hd₂; omega
  · intro he
    simp only [Option.some.injEq, Subtype.mk.injEq] at he
    exact hne he

private theorem hier_adj_child {S : Finset X} {H : Finset (Finset X)} (hH : IsHierarchy S H)
    {v c : Option {C // C ∈ H}} (hadj : (parGraph none (hierPar hH)).Adj v c)
    (hd : hierDepth H c = hierDepth H v + 1) : hierPar hH c = v ∧ c ≠ none := by
  rcases (parGraph_adj (hierDepth_par hH)).mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hierDepth_par hH v h1; rw [h2] at this; omega
  · exact ⟨h2, h1⟩

private theorem hier_beyond_subset {S : Finset X} {H : Finset (Finset X)}
    (hH : IsHierarchy S H) :
    ∀ n (C D : {C // C ∈ H}), (parGraph none (hierPar hH)).dist (some C) (some D) = n →
      Beyond (parGraph none (hierPar hH)) none (some C) (some D) → D.1 ⊆ C.1 := by
  have hpar := hierDepth_par hH
  have hG := parGraph_connected hpar
  have hdist := parGraph_dist (rfl : hierDepth H none = 0) hpar
  intro n
  induction n with
  | zero =>
    intro C D hn _
    have := (hG.dist_eq_zero_iff).mp hn
    simp only [Option.some.injEq] at this
    rw [this]
  | succ n ih =>
    intro C D hn hb
    have hne : (some C : Option {C // C ∈ H}) ≠ some D := by
      intro h; rw [h, SimpleGraph.dist_self] at hn; omega
    obtain ⟨c, hc, hdc, hcb⟩ := exists_child_toward hG hb hne
    rw [hdist, hdist] at hdc
    obtain ⟨hpc, hcn⟩ := hier_adj_child hH hc hdc
    obtain ⟨E, rfl⟩ := Option.ne_none_iff_exists'.mp hcn
    have hEC := (hierPar_some_eq_some hH C E).mp hpc
    have hn' : (parGraph none (hierPar hH)).dist (some E) (some D) = n := by
      unfold Beyond at hb hcb
      rw [hdist, hdist] at hb hcb
      omega
    exact (ih E D hn' hcb).trans hEC.1.1

private theorem hier_subset_beyond {S : Finset X} {H : Finset (Finset X)}
    (hH : IsHierarchy S H) :
    ∀ n (C D : {C // C ∈ H}), C.1.card - D.1.card = n → D.1 ⊆ C.1 →
      Beyond (parGraph none (hierPar hH)) none (some C) (some D) := by
  have hpar := hierDepth_par hH
  have hG := parGraph_connected hpar
  have hdist := parGraph_dist (rfl : hierDepth H none = 0) hpar
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C D hn hDC
  by_cases hCD : D = C
  · rw [hCD]; exact beyond_self _ _ _
  have hlt : D.1 ⊂ C.1 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hDC, fun h => hCD (Subtype.ext h)⟩
  have hDS : D.1 ≠ S := fun h => absurd (hlt.trans_le ((hH.2.1 C.1 C.2).2)) (h ▸ lt_irrefl _)
  obtain ⟨hPm, hPc⟩ := parentSet_spec hH D.2 hDS
  set P : {C // C ∈ H} := ⟨parentSet H D.1, hPm⟩
  have hPC : P.1 ⊆ C.1 := hPc.2 C.1 C.2 hlt
  have hcard : C.1.card - P.1.card < n := by
    have : D.1.card < P.1.card := Finset.card_lt_card hPc.1
    have := Finset.card_le_card hPC
    omega
  have h1 := ih _ hcard C P rfl hPC
  have hpd : hierPar hH (some D) = some P := (hierPar_some_eq_some hH P D).mpr hPc
  have hadj : (parGraph none (hierPar hH)).Adj (some P) (some D) :=
    (parGraph_adj hpar).mpr (Or.inr ⟨Option.some_ne_none D, hpd⟩)
  have hd : (parGraph none (hierPar hH)).dist none (some D) =
      (parGraph none (hierPar hH)).dist none (some P) + 1 := by
    rw [hdist, hdist, ← hpd]
    exact (hpar (some D) (Option.some_ne_none D)).symm
  exact beyond_trans hG h1 (beyond_of_adj_succ hadj hd)

end Hierarchy

/-- Every hierarchy on the taxa other than `a` is the cluster set, seen from the leaf `a`, of a
phylogenetic tree. -/
private theorem exists_tree_of_isHierarchy {X : Type} [Fintype X] [DecidableEq X] (a : X)
    (H : Finset (Finset X)) (hH : IsHierarchy (Finset.univ.erase a) H) :
    ∃ T : PhyloTree X, clusterSet T a = H := by
  classical
  have hpar := hierDepth_par hH
  have hsing : ∀ x, x ≠ a → ({x} : Finset X) ∈ H := fun x hx =>
    hH.2.2.1 x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
  let G := parGraph none (hierPar hH)
  let g : X → {v // G.degree v = 1} := fun x =>
    if hx : x = a then ⟨none, hier_degree_none hH⟩
    else ⟨some ⟨{x}, hsing x hx⟩, hier_degree_single hH _ (Finset.card_singleton x)⟩
  have hdeg1 : ∀ C : {C // C ∈ H}, G.degree (some C) = 1 → C.1.card = 1 := by
    intro C hC
    by_contra h
    have h3 : 3 ≤ G.degree (some C) :=
      hier_degree_ge hH C (by have := (hH.2.1 C.1 C.2).1.card_pos; omega)
    omega
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      by_cases hx : x = a <;> by_cases hy : y = a
      · rw [hx, hy]
      · simp [g, hx, hy] at hxy
      · simp [g, hx, hy] at hxy
      · simpa [g, hx, hy] using hxy
    · rintro ⟨v, hv⟩
      rcases v with _ | C
      · exact ⟨a, by simp [g]⟩
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hdeg1 C hv)
        have hxa : x ≠ a := by
          have := (hH.2.1 C.1 C.2).2 (hx ▸ Finset.mem_singleton_self x)
          exact Finset.ne_of_mem_erase this
        refine ⟨x, ?_⟩
        simp only [g, hxa, dite_false, Subtype.mk.injEq, Option.some.injEq]
        exact Subtype.ext hx.symm
  let T : PhyloTree X :=
    { V := Option {C // C ∈ H}
      G := G
      isTree := parGraph_isTree hpar
      label := Equiv.ofBijective g hg
      internal_degree := by
        intro v hv
        rcases v with _ | C
        · exact absurd (hier_degree_none hH) hv
        · refine hier_degree_ge hH C ?_
          have := (hH.2.1 C.1 C.2).1.card_pos
          have : C.1.card ≠ 1 := fun h => hv (hier_degree_single hH C h)
          omega }
  have hla : (T.label a : T.V) = none := by simp [T, g]
  have hlx : ∀ x (hx : x ≠ a), (T.label x : T.V) = some ⟨{x}, hsing x hx⟩ := by
    intro x hx; simp [T, g, hx]
  have hcl : ∀ C : {C // C ∈ H}, cluster T a (some C) = C.1 := by
    intro C
    ext x
    rw [cluster_mem]
    constructor
    · rintro ⟨hx, hb⟩
      rw [hla, hlx x hx] at hb
      exact hier_beyond_subset hH _ C ⟨{x}, hsing x hx⟩ rfl hb (Finset.mem_singleton_self x)
    · intro hxC
      have hx : x ≠ a := Finset.ne_of_mem_erase ((hH.2.1 C.1 C.2).2 hxC)
      refine ⟨hx, ?_⟩
      rw [hla, hlx x hx]
      exact hier_subset_beyond hH _ C ⟨{x}, hsing x hx⟩ rfl
        (Finset.singleton_subset_iff.mpr hxC)
  refine ⟨T, ?_⟩
  ext C
  simp only [clusterSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    rcases v with _ | D
    · have := cluster_root T a
      rw [hla] at this
      rw [this]
      exact hH.1
    · rw [hcl]; exact D.2
  · intro hC
    exact ⟨some ⟨C, hC⟩, hcl ⟨C, hC⟩⟩

/-! ### Binary trees -/

section Binary

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree
  isBinaryHierarchy_clusterSet exists_clusterSet_eq clusterSet_eq_of_iso)

/-- A binary phylogenetic tree as an unrooted binary tree. -/
private def toUBT {X : Type} (B : PhyloTree X) (hB : B.IsBinary) : UnrootedBinaryTree X where
  V := B.V
  G := B.G
  isTree := B.isTree
  label := B.label
  degree_eq_three := hB

/-- An unrooted binary tree as a phylogenetic tree. -/
private def ofUBT {X : Type} (U : UnrootedBinaryTree X) : PhyloTree X where
  V := U.V
  G := U.G
  isTree := U.isTree
  label := U.label
  internal_degree v hv := (U.degree_eq_three v hv).ge

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem clusterSet_toUBT (B : PhyloTree X) (hB : B.IsBinary) (a : X) :
    MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.clusterSet (toUBT B hB) a =
      clusterSet B a := rfl

private theorem clusterSet_ofUBT (U : UnrootedBinaryTree X) (a : X) :
    clusterSet (ofUBT U) a =
      MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.clusterSet U a := rfl

private theorem card_splits_add (B : PhyloTree X) (hB : B.IsBinary) (a : X) :
    (splits B a).card + (triv a).card + 1 = 2 * (Finset.univ.erase a).card := by
  have h := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet (toUBT B hB) a)
  rw [clusterSet_toUBT, clusterSet_eq_union, Finset.card_union_of_disjoint] at h
  · exact h
  · rw [Finset.disjoint_left]
    intro A hA
    have hc := (mem_splits.mp hA).1
    exact (nontrivial_iff (notMem_of_mem_clusterSet hc) (clusterSet_nonempty hc)).mp
      (mem_splits.mp hA).2

/-- All binary trees on the same taxa have equally many splits. -/
private theorem card_splits_eq {B D : PhyloTree X} (hB : B.IsBinary) (hD : D.IsBinary)
    (a : X) : (splits B a).card = (splits D a).card := by
  have := card_splits_add B hB a
  have := card_splits_add D hD a
  omega

/-- Isomorphic binary trees have the same splits. -/
private theorem splits_eq_of_iso {B D : PhyloTree X} (hB : B.IsBinary) (hD : D.IsBinary)
    (a : X) (h : B.Iso D) : splits B a = splits D a := by
  have hc : clusterSet B a = clusterSet D a := by
    rw [← clusterSet_toUBT B hB, ← clusterSet_toUBT D hD]
    exact clusterSet_eq_of_iso (T := toUBT B hB) (T' := toUBT D hD) h a
  ext A
  rw [mem_splits, mem_splits, hc]

private theorem nonempty_subset_of_nontrivial {a : X} {A : Finset X}
    (h : a ∉ A ∧ 1 < A.card ∧ 1 < Aᶜ.card) : A.Nonempty ∧ A ⊆ Finset.univ.erase a :=
  ⟨Finset.card_pos.mp (by omega),
    fun x hx => Finset.mem_erase.mpr ⟨fun e => h.1 (e ▸ hx), Finset.mem_univ x⟩⟩

/-- Every pairwise compatible family of non-trivial splits is displayed by a binary tree. -/
private theorem exists_binary_superset (a : X) (hS : (Finset.univ.erase a).Nonempty)
    (K : Finset (Finset X)) (hK : ∀ A ∈ K, a ∉ A ∧ 1 < A.card ∧ 1 < Aᶜ.card)
    (hc : ∀ A ∈ K, ∀ B ∈ K, Compatible A B) :
    ∃ B : PhyloTree X, B.IsBinary ∧ K ⊆ splits B a := by
  have hF : ∀ C ∈ K, C.Nonempty ∧ C ⊆ Finset.univ.erase a := fun C hC =>
    nonempty_subset_of_nontrivial (hK C hC)
  have hlam : ∀ C ∈ K, ∀ D ∈ K, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := fun C hC D hD =>
    (compatible_iff_nested_or_disjoint (hK C hC).1 (hK D hD).1).mp (hc C hC D hD)
  obtain ⟨H, hH, hKH⟩ := exists_isBinaryHierarchy_superset hS hF hlam
  obtain ⟨U, hU⟩ := exists_clusterSet_eq a H hH
  refine ⟨ofUBT U, U.degree_eq_three, fun A hA => mem_splits.mpr ⟨?_, (hK A hA).2⟩⟩
  rw [clusterSet_ofUBT, hU]
  exact hKH hA

end Binary

/-! ### Resolving a vertex of degree at least four -/

section Resolve

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem compatible_self (A : Finset X) : Compatible A A :=
  Or.inr (Or.inl disjoint_compl_right)

/-- At a vertex `v`, the union of the clusters of two children is compatible with every
cluster. -/
private theorem compatible_union_children (T : PhyloTree X) (a : X) {v c c' : T.V}
    (ha : T.G.Adj v c) (ha' : T.G.Adj v c')
    (hd : T.G.dist (T.label a) c = T.G.dist (T.label a) v + 1)
    (hd' : T.G.dist (T.label a) c' = T.G.dist (T.label a) v + 1) (w : T.V) :
    Compatible (cluster T a c ∪ cluster T a c') (cluster T a w) := by
  have hG := T.isTree
  have hK : cluster T a c ∪ cluster T a c' ⊆ cluster T a v :=
    Finset.union_subset (cluster_mono T a (beyond_of_adj_succ ha hd))
      (cluster_mono T a (beyond_of_adj_succ ha' hd'))
  have haK : a ∉ cluster T a c ∪ cluster T a c' := by
    simp only [Finset.mem_union, not_or]
    exact ⟨notMem_cluster T a c, notMem_cluster T a c'⟩
  rw [compatible_iff_nested_or_disjoint haK (notMem_cluster T a w)]
  by_cases hm : ∃ x, x ∈ cluster T a v ∧ x ∈ cluster T a w
  · obtain ⟨x, hxv, hxw⟩ := hm
    rcases le_total (T.G.dist (T.label a) w) (T.G.dist (T.label a) v) with hwv | hvw
    · exact Or.inl (hK.trans (cluster_mono T a (beyond_of_meet T a hxw hxv hwv)))
    · have hb := beyond_of_meet T a hxv hxw hvw
      by_cases he : v = w
      · subst he
        exact Or.inl hK
      obtain ⟨c'', ha'', hd'', hb''⟩ := exists_child_toward hG.connected hb he
      have hw'' := cluster_mono T a hb''
      by_cases h1 : c'' = c
      · subst h1
        exact Or.inr (Or.inl (hw''.trans Finset.subset_union_left))
      by_cases h2 : c'' = c'
      · subst h2
        exact Or.inr (Or.inl (hw''.trans Finset.subset_union_right))
      refine Or.inr (Or.inr ?_)
      rw [Finset.disjoint_left]
      intro y hy hyw
      have hy'' := cluster_mem T a c'' y |>.mp (hw'' hyw)
      rcases Finset.mem_union.mp hy with hy | hy
      · exact children_disjoint hG h1 hd'' hd hy''.2 ((cluster_mem T a c y).mp hy).2
      · exact children_disjoint hG h2 hd'' hd' hy''.2 ((cluster_mem T a c' y).mp hy).2
  · refine Or.inr (Or.inr ?_)
    rw [Finset.disjoint_left]
    exact fun x hx hxw => hm ⟨x, hK hx, hxw⟩

/-- A tree that is not binary has two incompatible non-trivial splits, each compatible with
all of its splits. -/
private theorem exists_incompatible (T : PhyloTree X) (a : X) (hnb : ¬ T.IsBinary) :
    ∃ A₁ A₂ : Finset X,
      (a ∉ A₁ ∧ 1 < A₁.card ∧ 1 < A₁ᶜ.card ∧ ∀ D ∈ splits T a, Compatible A₁ D) ∧
      (a ∉ A₂ ∧ 1 < A₂.card ∧ 1 < A₂ᶜ.card ∧ ∀ D ∈ splits T a, Compatible A₂ D) ∧
      ¬ Compatible A₁ A₂ := by
  classical
  have hG := T.isTree
  obtain ⟨v, hv1, hv3⟩ : ∃ v, T.G.degree v ≠ 1 ∧ T.G.degree v ≠ 3 := by
    by_contra h
    exact hnb fun v hv => by_contra fun h3 => h ⟨v, hv, h3⟩
  have hv4 : 4 ≤ T.G.degree v := by have := T.internal_degree v hv1; omega
  have hvs : v ≠ T.label a := fun e => hv1 (e ▸ degree_label T a)
  obtain ⟨p, -, -, hcard, hch⟩ := children_card hG hvs
  obtain ⟨c₁, m₁, c₂, m₂, c₃, m₃, h12, h13, h23⟩ :=
    (Finset.two_lt_card (s := (T.G.neighborFinset v).erase p)).mp (by omega)
  obtain ⟨a₁, d₁⟩ := hch c₁ m₁
  obtain ⟨a₂, d₂⟩ := hch c₂ m₂
  obtain ⟨a₃, d₃⟩ := hch c₃ m₃
  have hcs : ∀ {c}, T.G.dist (T.label a) c = T.G.dist (T.label a) v + 1 → c ≠ T.label a := by
    intro c hc e; rw [e, SimpleGraph.dist_self] at hc; omega
  have hdisj : ∀ {c c' : T.V} {x : X}, c ≠ c' →
      T.G.dist (T.label a) c = T.G.dist (T.label a) v + 1 →
      T.G.dist (T.label a) c' = T.G.dist (T.label a) v + 1 →
      x ∈ cluster T a c → x ∉ cluster T a c' := by
    intro c c' x hne hc hc' hx hx'
    exact children_disjoint hG hne hc hc' ((cluster_mem T a c x).mp hx).2
      ((cluster_mem T a c' x).mp hx').2
  obtain ⟨x₁, hx₁⟩ := cluster_nonempty T a (hcs d₁)
  obtain ⟨x₂, hx₂⟩ := cluster_nonempty T a (hcs d₂)
  obtain ⟨x₃, hx₃⟩ := cluster_nonempty T a (hcs d₃)
  have hspl : ∀ {c c' c''}, T.G.Adj v c → T.G.Adj v c' →
      T.G.dist (T.label a) c = T.G.dist (T.label a) v + 1 →
      T.G.dist (T.label a) c' = T.G.dist (T.label a) v + 1 →
      T.G.dist (T.label a) c'' = T.G.dist (T.label a) v + 1 → c ≠ c' → c ≠ c'' → c' ≠ c'' →
      ∀ {y y' y''}, y ∈ cluster T a c → y' ∈ cluster T a c' → y'' ∈ cluster T a c'' →
      a ∉ cluster T a c ∪ cluster T a c' ∧ 1 < (cluster T a c ∪ cluster T a c').card ∧
        1 < (cluster T a c ∪ cluster T a c')ᶜ.card ∧
        ∀ D ∈ splits T a, Compatible (cluster T a c ∪ cluster T a c') D := by
    intro c c' c'' ha ha' hd hd' hd'' hne hne' hne'' y y' y'' hy hy' hy''
    refine ⟨?_, ?_, ?_, fun D hD => ?_⟩
    · simp only [Finset.mem_union, not_or]
      exact ⟨notMem_cluster T a c, notMem_cluster T a c'⟩
    · exact Finset.one_lt_card.mpr ⟨y, Finset.mem_union_left _ hy, y',
        Finset.mem_union_right _ hy', fun e => hdisj hne hd hd' hy (e ▸ hy')⟩
    · refine Finset.one_lt_card.mpr ⟨a, ?_, y'', ?_, ?_⟩
      · simp only [Finset.mem_compl, Finset.mem_union, not_or]
        exact ⟨notMem_cluster T a c, notMem_cluster T a c'⟩
      · simp only [Finset.mem_compl, Finset.mem_union, not_or]
        exact ⟨hdisj (Ne.symm hne') hd'' hd hy'', hdisj (Ne.symm hne'') hd'' hd' hy''⟩
      · rintro rfl
        exact notMem_cluster T _ c'' hy''
    · obtain ⟨w, rfl⟩ := mem_clusterSet.mp (mem_splits.mp hD).1
      exact compatible_union_children T a ha ha' hd hd' w
  refine ⟨cluster T a c₁ ∪ cluster T a c₂, cluster T a c₂ ∪ cluster T a c₃,
    hspl a₁ a₂ d₁ d₂ d₃ h12 h13 h23 hx₁ hx₂ hx₃,
    hspl a₂ a₃ d₂ d₃ d₁ h23 (Ne.symm h12) (Ne.symm h13) hx₂ hx₃ hx₁, ?_⟩
  have ha₁ : a ∉ cluster T a c₁ ∪ cluster T a c₂ := by
    simp only [Finset.mem_union, not_or]
    exact ⟨notMem_cluster T a c₁, notMem_cluster T a c₂⟩
  have ha₂ : a ∉ cluster T a c₂ ∪ cluster T a c₃ := by
    simp only [Finset.mem_union, not_or]
    exact ⟨notMem_cluster T a c₂, notMem_cluster T a c₃⟩
  rw [compatible_iff_nested_or_disjoint ha₁ ha₂]
  rintro (h | h | h)
  · rcases Finset.mem_union.mp (h (Finset.mem_union_left _ hx₁)) with h' | h'
    · exact hdisj h12 d₁ d₂ hx₁ h'
    · exact hdisj h13 d₁ d₃ hx₁ h'
  · rcases Finset.mem_union.mp (h (Finset.mem_union_right _ hx₃)) with h' | h'
    · exact hdisj (Ne.symm h13) d₃ d₁ hx₃ h'
    · exact hdisj (Ne.symm h23) d₃ d₂ hx₃ h'
  · exact Finset.disjoint_left.mp h (Finset.mem_union_right _ hx₂)
      (Finset.mem_union_left _ hx₂)

end Resolve

private theorem card_symmDiff_add {Y : Type} [DecidableEq Y] (A B : Finset Y) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : A ∆ B = (A \ B) ∪ (B \ A) := symmDiff_def A B
  have h2 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h3 := Finset.card_sdiff_add_card_inter A B
  have h4 := Finset.card_sdiff_add_card_inter B A
  rw [h1, Finset.card_union_of_disjoint h2]
  rw [Finset.inter_comm] at h4
  omega

private theorem mem_compatibleTargetSplits {X : Type} [Fintype X] [DecidableEq X] {a : X}
    {t : PhyloTree X} {F : Finset (Finset X)} {A : Finset X} :
    A ∈ compatibleTargetSplits a t F ↔ A ∈ F ∧ ∀ D ∈ splits t a, Compatible A D := by
  unfold compatibleTargetSplits
  simp only [Finset.mem_filter]

/-- RF-optimal refinement adds all compatible target bipartitions. For finite singly-labelled
unrooted phylogenetic trees `T` on `X` and possibly non-binary `t` on `R ⊆ X`, let `F` be the
non-trivial bipartitions of `T|R`, with degree-two vertices suppressed, and `C₀` those compatible
with `t`. The union `C(t) ∪ C₀` is pairwise compatible and determines a unique labelled topology
`t'`. A binary refinement of `t` is RF-optimal iff it contains `C₀`, equivalently iff it refines
`t'`. Binary refinements of `t'` exist, and every such refinement is optimal. The optimum is
unique up to label-preserving graph isomorphism iff `t'` is binary. The taxon `a` only chooses
one side of each bipartition and does not impose a rooting on any tree.

Source: S. Christensen, E. K. Molloy, P. Vachaspati, A. Yammanuru and T. Warnow,
"Non-parametric correction of estimated gene trees using TRACTION", Algorithms for Molecular
Biology 15:1 (2020), "TRACTION algorithm", Step 1, Theorem 1 and Corollary 1,
https://doi.org/10.1186/s13015-019-0161-8. -/
public theorem rfOptimalRefinement_iff_contains_compatibleSplits
    (X : Type) [Fintype X] [DecidableEq X] (R : Finset X)
    (T : PhyloTree X) (t : PhyloTree R) (a : R) :
    let F := restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a
    let C₀ := compatibleTargetSplits a t F
    let C := splits t a ∪ C₀
    (∀ A ∈ C, ∀ D ∈ C, Compatible A D) ∧
    ∃ t' : PhyloTree R,
      splits t' a = C ∧
      (∀ U : PhyloTree R, splits U a = C → t'.Iso U) ∧
      (∀ B : PhyloTree R, B.IsBinary → Refines a B t →
        (IsOptimal a t F B ↔ C₀ ⊆ splits B a) ∧
        (C₀ ⊆ splits B a ↔ Refines a B t')) ∧
      (∃ B : PhyloTree R, B.IsBinary ∧ Refines a B t') ∧
      (∀ B : PhyloTree R, B.IsBinary → Refines a B t' → IsOptimal a t F B) ∧
      ((∃ B : PhyloTree R, IsOptimal a t F B ∧
        ∀ D : PhyloTree R, IsOptimal a t F D → B.Iso D) ↔ t'.IsBinary)
    := by
  intro F C₀ C
  have hS : (Finset.univ.erase a).Nonempty := univ_erase_nonempty t a
  have hC₀ : ∀ {A}, A ∈ C₀ ↔ A ∈ F ∧ ∀ D ∈ splits t a, Compatible A D :=
    mem_compatibleTargetSplits
  have hFc : ∀ A ∈ F, ∀ B ∈ F, Compatible A B := by
    intro A hA B hB
    obtain ⟨⟨A₀, hA₀, hAA⟩, -⟩ := mem_restrictedSplits.mp hA
    obtain ⟨⟨B₀, hB₀, hBB⟩, -⟩ := mem_restrictedSplits.mp hB
    exact compatible_restrict _ hAA hBB (compatible_of_mem_edgeSides T (a : X) hA₀ hB₀)
  have hC₀F : C₀ ⊆ F := fun A hA => (hC₀.mp hA).1
  have hCcompat : ∀ A ∈ C, ∀ D ∈ C, Compatible A D := by
    intro A hA D hD
    rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_union.mp hD with hD | hD
    · exact compatible_of_mem_splits hA hD
    · exact ((hC₀.mp hD).2 A hA).symm
    · exact (hC₀.mp hA).2 D hD
    · exact hFc A (hC₀.mp hA).1 D (hC₀.mp hD).1
  have hCnt : ∀ A ∈ C, a ∉ A ∧ 1 < A.card ∧ 1 < Aᶜ.card := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · have h := mem_splits.mp hA
      exact ⟨notMem_of_mem_clusterSet h.1, h.2⟩
    · exact (mem_restrictedSplits.mp (hC₀.mp hA).1).2
  have hHier := isHierarchy_completion hS (fun A hA => nonempty_subset_of_nontrivial (hCnt A hA))
    fun A hA D hD => (compatible_iff_nested_or_disjoint (hCnt A hA).1 (hCnt D hD).1).mp
      (hCcompat A hA D hD)
  obtain ⟨t', ht'⟩ := exists_tree_of_isHierarchy a _ hHier
  have hsplits' : splits t' a = C := by
    ext A
    rw [mem_splits, ht']
    constructor
    · rintro ⟨hA, h⟩
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hA
      rcases hA with rfl | hA | ⟨x, -, rfl⟩
      · rw [card_compl_univ_erase] at h
        omega
      · exact hA
      · simp at h
    · intro hA
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hA), (hCnt A hA).2⟩
  obtain ⟨D₀, hD₀b, hD₀⟩ := exists_binary_superset a hS C hCnt hCcompat
  have hinter : ∀ B : PhyloTree R, Refines a B t → splits B a ∩ F ⊆ C₀ := by
    intro B hBt A hA
    rw [Finset.mem_inter] at hA
    exact hC₀.mpr ⟨hA.2, fun D hD => compatible_of_mem_splits hA.1 (hBt hD)⟩
  have hrf : ∀ B : PhyloTree R,
      rfDistance (splits B a) F + 2 * (splits B a ∩ F).card = (splits B a).card + F.card :=
    fun B => card_symmDiff_add _ _
  have hD₀t : Refines a D₀ t := fun A hA => hD₀ (Finset.mem_union_left _ hA)
  have hD₀inter : splits D₀ a ∩ F = C₀ := Finset.Subset.antisymm (hinter D₀ hD₀t)
    fun A hA => Finset.mem_inter.mpr ⟨hD₀ (Finset.mem_union_right _ hA), hC₀F hA⟩
  have hopt_iff : ∀ B : PhyloTree R, B.IsBinary → Refines a B t →
      (IsOptimal a t F B ↔ C₀ ⊆ splits B a) := by
    intro B hB hBt
    constructor
    · rintro ⟨-, -, hmin⟩
      have h1 := hmin D₀ hD₀b hD₀t
      have h2 := hrf B
      have h3 := hrf D₀
      have h4 := card_splits_eq hB hD₀b a
      rw [hD₀inter] at h3
      have h5 : splits B a ∩ F = C₀ :=
        Finset.eq_of_subset_of_card_le (hinter B hBt) (by omega)
      rw [← h5]
      exact Finset.inter_subset_left
    · intro hsub
      have hBinter : splits B a ∩ F = C₀ := Finset.Subset.antisymm (hinter B hBt)
        fun A hA => Finset.mem_inter.mpr ⟨hsub hA, hC₀F hA⟩
      refine ⟨hB, hBt, fun D hD hDt => ?_⟩
      have h1 := hrf B
      have h2 := hrf D
      have h3 := card_splits_eq hB hD a
      have h4 := Finset.card_le_card (hinter D hDt)
      rw [hBinter] at h1
      omega
  have hC_iff : ∀ B : PhyloTree R, Refines a B t → (C₀ ⊆ splits B a ↔ Refines a B t') := by
    intro B hBt
    unfold Refines
    rw [hsplits']
    constructor
    · intro h A hA
      rcases Finset.mem_union.mp hA with hA | hA
      · exact hBt hA
      · exact h hA
    · exact fun h A hA => h (Finset.mem_union_right _ hA)
  have hrefines : ∀ B : PhyloTree R, C ⊆ splits B a → Refines a B t' := fun B h => by
    unfold Refines
    rw [hsplits']
    exact h
  have hopt' : ∀ B : PhyloTree R, B.IsBinary → Refines a B t' → IsOptimal a t F B := by
    intro B hB hBt'
    have hBt : Refines a B t := fun A hA => hBt' (hsplits' ▸ Finset.mem_union_left _ hA)
    exact (hopt_iff B hB hBt).mpr ((hC_iff B hBt).mpr hBt')
  refine ⟨hCcompat, t', hsplits', fun U hU => iso_of_splits_eq (hsplits'.trans hU.symm),
    fun B hB hBt => ⟨hopt_iff B hB hBt, hC_iff B hBt⟩, ⟨D₀, hD₀b, hrefines D₀ hD₀⟩, hopt', ?_⟩
  constructor
  · rintro ⟨B, hBopt, hBall⟩
    by_contra hnb
    obtain ⟨A₁, A₂, h₁, h₂, hinc⟩ := exists_incompatible t' a hnb
    rw [hsplits'] at h₁ h₂
    have hext : ∀ A : Finset R, (a ∉ A ∧ 1 < A.card ∧ 1 < Aᶜ.card ∧ ∀ D ∈ C, Compatible A D) →
        ∃ B' : PhyloTree R, IsOptimal a t F B' ∧ A ∈ splits B' a := by
      intro A hA
      obtain ⟨B', hB'b, hB'⟩ := exists_binary_superset a hS (insert A C)
        (by
          intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD
          · exact ⟨hA.1, hA.2.1, hA.2.2.1⟩
          · exact hCnt D hD)
        (by
          intro D hD E hE
          rcases Finset.mem_insert.mp hD with hD | hD <;>
            rcases Finset.mem_insert.mp hE with hE | hE
          · rw [hD, hE]
            exact compatible_self _
          · rw [hD]
            exact hA.2.2.2 E hE
          · rw [hE]
            exact (hA.2.2.2 D hD).symm
          · exact hCcompat D hD E hE)
      refine ⟨B', hopt' B' hB'b (hrefines B' fun D hD => hB' (Finset.mem_insert_of_mem hD)),
        hB' (Finset.mem_insert_self _ _)⟩
    obtain ⟨B₁, hB₁, hA₁⟩ := hext A₁ h₁
    obtain ⟨B₂, hB₂, hA₂⟩ := hext A₂ h₂
    have e₁ := splits_eq_of_iso hBopt.1 hB₁.1 a (hBall B₁ hB₁)
    have e₂ := splits_eq_of_iso hBopt.1 hB₂.1 a (hBall B₂ hB₂)
    rw [← e₁] at hA₁
    rw [← e₂] at hA₂
    exact hinc (compatible_of_mem_splits hA₁ hA₂)
  · intro ht'b
    refine ⟨t', hopt' t' ht'b fun A hA => hA, fun D hD => ?_⟩
    have hDt := hD.2.1
    have h1 : Refines a D t' := (hC_iff D hDt).mp ((hopt_iff D hD.1 hDt).mp hD)
    exact iso_of_splits_eq (Finset.eq_of_subset_of_card_le h1
      (by rw [card_splits_eq hD.1 ht'b a]))

end WantedExt.Biology.RFOptimalRefinementWanted
