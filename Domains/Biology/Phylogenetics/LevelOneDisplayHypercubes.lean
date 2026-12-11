/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeHamiltonian
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.SimpleGraph.MissingEdgeCycle

/-!
# Reticulation switchings and displayed cluster systems

A switching chooses an actual incoming arc at each reticulation of a finite rooted binary
network. The resulting arborescence records the displayed tree by its family of nonempty
leaf clusters: deleting an unlabelled dead end removes an empty cluster, and suppressing a
unary vertex removes a duplicate. The underlying network type also permits parallel arcs;
the switching construction and cardinality bound do not require distinct parents.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

/-- For a finite rooted binary network `N`, its reticulations are the vertices of indegree two,
counting incoming arcs with multiplicity.

Sources: J. Döcker, S. Linz and C. Semple, *Hypercubes and Hamilton cycles of display sets of
rooted phylogenetic networks*, arXiv:2211.06549, §2 (without parallel arcs there). -/
abbrev Reticulation := {v : V // Nat.card {e : E // N.tgt e = v} = 2}

/-- A finite rooted binary network (in the simple-digraph convention) has **level one** if it
has no parallel arcs and any two underlying simple cycles sharing a vertex have the same edges.
The test uses edge sets, not based walks, so reversing a traversal or changing its start does
not create another cycle.

Sources: J. Döcker, S. Linz and C. Semple, arXiv:2211.06549, §2, level-1 networks. -/
def IsLevelOne : Prop :=
  Function.Injective (fun e => (N.src e, N.tgt e)) ∧
    ∀ ⦃a b⦄ (p : N.toGraph.toSimpleGraph.Walk a a) (q : N.toGraph.toSimpleGraph.Walk b b),
      p.IsCycle → q.IsCycle → (∃ v, v ∈ p.support ∧ v ∈ q.support) →
      ∀ e, e ∈ p.edges ↔ e ∈ q.edges

/-- A reticulation lies on a non-trivial cycle when an underlying simple cycle through the vertex
has at least four edges (equivalently, four distinct vertices). In a level-1 network its cycle
is unique up to its edge set. This predicate does not count triangles.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, just before Observation 5.2. -/
def IsNontrivialReticulation (r : N.Reticulation) : Prop :=
  ∃ a, ∃ p : N.toGraph.toSimpleGraph.Walk a a,
    p.IsCycle ∧ (⟨r.1, trivial⟩ : N.toGraph.vertexSet) ∈ p.support ∧ 4 ≤ p.length

/-- In a finite rooted binary level-1 network, an underlying edge incident with a vertex of a
simple cycle but not belonging to that cycle is a bridge. The edge can therefore separate a
pendant component even when that component contains further reticulations.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2, 5; derived here from cycle disjointness. -/
theorem IsLevelOne.isBridge_of_incident_cycle {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne)
    {a v w} (p : N.toGraph.toSimpleGraph.Walk a a) (hp : p.IsCycle) (hv : v ∈ p.support)
    (hvw : N.toGraph.toSimpleGraph.Adj v w) (hoff : s(v, w) ∉ p.edges) :
    N.toGraph.toSimpleGraph.IsBridge s(v, w) := by
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem
    (N.toGraph.toSimpleGraph.mem_edgeSet.mpr hvw)).mpr
  intro b q hq he
  exact hoff ((hN.2 p q hp hq ⟨v, hv, q.fst_mem_support_of_mem_edges he⟩ _).mpr he)

/-- In a finite rooted binary network `N`, a switching chooses one of the two actual incoming
arcs at each reticulation, independently. No choice is needed at any other vertex.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §3, ordered binary assignments. -/
abbrev Switching := (r : N.Reticulation) → {e : E // N.tgt e = r.1}

/-- For a switching `s` of a finite rooted binary network `N`, the switched digraph retains all
arcs except the unchosen incoming arc at each reticulation. Its vertex set is unchanged.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §3, the directed spanning tree `S`. -/
def switchedDigraph (s : N.Switching) : Digraph V where
  Adj u v := ∃ e, N.src e = u ∧ N.tgt e = v ∧
    ∀ h : Nat.card {f // N.tgt f = v} = 2, e = (s ⟨v, h⟩).1

private theorem switched_le (s : N.Switching) {u v : V} (h : (N.switchedDigraph s).Adj u v) :
    N.toDigraph.Adj u v := by
  obtain ⟨e, he, he', _⟩ := h
  exact ⟨e, he, he'⟩

private theorem unique_parent (s : N.Switching) {v : V} (hv : v ≠ N.root) :
    ∃! u, (N.switchedDigraph s).Adj u v := by
  by_cases hr : Nat.card {f // N.tgt f = v} = 2
  · let e := s ⟨v, hr⟩
    refine ⟨N.src e.1, ⟨e.1, rfl, e.2, fun _ => rfl⟩, ?_⟩
    rintro u ⟨f, hfu, _, hf⟩
    exact hfu.symm.trans (congrArg N.src (hf hr))
  · have h1 : Nat.card {f // N.tgt f = v} = 1 := by
      rcases N.degree_cases v hv with h | h | h <;> omega
    obtain ⟨hs, ⟨e⟩⟩ := Nat.card_eq_one_iff_unique.mp h1
    refine ⟨N.src e.1, ⟨e.1, rfl, e.2, fun h => (hr h).elim⟩, ?_⟩
    rintro u ⟨f, hfu, hf, _⟩
    exact hfu.symm.trans (congrArg (fun a : {g // N.tgt g = v} => N.src a.1)
      (hs.elim ⟨f, hf⟩ e))

/-- For every switching of a finite rooted binary network, the retained arcs form an arborescence
on all the original vertices with the original root. Unlabelled dead ends are not yet removed.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §3, the spanning tree of a bit string. -/
theorem switchedDigraph_isRootedTree (s : N.Switching) :
    (N.switchedDigraph s).IsRootedTree N.root := by
  refine Digraph.isRootedTree_iff.mpr ⟨?_, fun _ hv => N.unique_parent s hv, ?_⟩
  · exact fun u h => N.not_transGen_root u (.single (N.switched_le s h))
  · intro v
    induction v using N.wellFounded_adj.induction with
    | h v ih =>
      by_cases hv : v = N.root
      · exact hv ▸ .refl
      · obtain ⟨p, hp, _⟩ := N.unique_parent s hv
        exact (ih p (N.switched_le s hp)).tail hp

/-- For a switching `s` of a finite rooted binary network `N`, the cluster at `v` is the set of
labels reachable from `v` along retained parent-to-child arcs, including a path of length zero.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3 (clusters and switchings). -/
def switchedCluster (s : N.Switching) (v : V) : Set X :=
  {x | Relation.ReflTransGen (N.switchedDigraph s).Adj v (N.leaf x)}

/-- For a switching `s` of a finite rooted binary network `N`, the displayed cluster family
contains exactly the distinct nonempty sets of labels below vertices of the switched tree.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3 (clusters and suppression). -/
def displayedClusters (s : N.Switching) : Set (Set X) :=
  {A | A.Nonempty ∧ ∃ v, N.switchedCluster s v = A}

/-- For any finite rooted binary network and switching, the cluster of its root contains all taxa.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3; derived here from root reachability. -/
theorem switchedCluster_root (s : N.Switching) : N.switchedCluster s N.root = Set.univ :=
  Set.eq_univ_of_forall fun x => (N.switchedDigraph_isRootedTree s).2.2.2 (N.leaf x)

/-- A finite rooted binary network with `k` reticulations has exactly `2 ^ k` switchings. These
are choices of arcs, not tree topologies; different choices are counted even if they agree
after suppression.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §3 (ordered binary assignments). -/
theorem card_switching : Nat.card N.Switching = 2 ^ Nat.card N.Reticulation := by
  classical
  let _ := Fintype.ofFinite N.Reticulation
  have two (r : N.Reticulation) : Nat.card {e // N.tgt e = r.1} = 2 := r.2
  rw [Nat.card_pi]
  simp only [two, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- In a finite rooted binary network with `k` reticulations the number of distinct displayed
cluster families is at most `2 ^ k`, even if different switchings display the same tree.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2, display set size. -/
theorem ncard_displayedClusters_le : (Set.range N.displayedClusters).ncard ≤
    2 ^ Nat.card N.Reticulation := by
  rw [← N.card_switching, ← Set.ncard_univ (α := N.Switching), ← Set.image_univ]
  exact Set.ncard_image_le

/-- For a finite rooted binary network with `k` reticulations, the number of distinct displayed
cluster families is `2 ^ k` if and only if two switchings displaying the same family are equal.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Theorem 4.1, cardinality argument. -/
theorem maximum_displayedClusters_iff : (Set.range N.displayedClusters).ncard =
    2 ^ Nat.card N.Reticulation ↔ Function.Injective N.displayedClusters := by
  rw [← N.card_switching, ← Set.ncard_univ (α := N.Switching), ← Set.image_univ,
    Set.ncard_image_iff, Set.injOn_univ]

/-- Pruning the pendant cluster `A` from a rooted tree with cluster family `H` removes `A` from
all clusters, discards empty results and identifies equal results. This set formula is defined
for any family of subsets, without requiring that `A` is a cluster.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 and proof of Theorem 6.8. -/
def prunedClusters {X : Type*} (H : Set (Set X)) (A : Set X) : Set (Set X) :=
  {B | B.Nonempty ∧ ∃ C ∈ H, C \ A = B}

/-- The one-prune-and-regraft graph on a set `P` of rooted trees represented by cluster families.
Two distinct families are joined if they contain a common pendant cluster `A`, agree on all its
subclusters, and give the same remaining tree after pruning `A`. On arbitrary families the same
formula simply defines a simple graph.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 and proof of Theorem 6.8 (line 6). -/
def clusterSPRGraph {X : Type*} (P : Set (Set (Set X))) : SimpleGraph P where
  Adj H K := H ≠ K ∧ ∃ A, A ∈ H.1 ∧ A ∈ K.1 ∧
    (∀ B ⊆ A, B ∈ H.1 ↔ B ∈ K.1) ∧ prunedClusters H.1 A = prunedClusters K.1 A
  symm.symm := fun _ _ ⟨hne, A, hH, hK, hsub, hprune⟩ =>
    ⟨hne.symm, A, hK, hH, fun B hB => (hsub B hB).symm, hprune.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

private abbrev Reach (s : N.Switching) := Relation.ReflTransGen (N.switchedDigraph s).Adj

private abbrev AgreeOff (s t : N.Switching) (r : V) :=
  ∀ u v, v ≠ r → ((N.switchedDigraph s).Adj u v ↔ (N.switchedDigraph t).Adj u v)

private theorem agreeOff_symm {s t : N.Switching} {r : V} (h : N.AgreeOff s t r) :
    N.AgreeOff t s r := fun u v hv => (h u v hv).symm

-- Replaying a path below the cut is possible: it cannot cross the cut from above again.
private theorem replay_below {s t : N.Switching} {r u v : V} (h : N.AgreeOff s t r)
    (hru : N.Reach s r u) (huv : N.Reach s u v) : N.Reach t u v := by
  induction huv with
  | refl => exact .refl
  | @tail a b hua hab ih =>
    refine ih.tail ((h a b ?_).mp hab)
    rintro rfl
    exact N.isAcyclic b (Relation.TransGen.mono (fun _ _ e => N.switched_le s e) _ _
      (Relation.TransGen.tail' (hru.trans hua) hab))

private theorem below_eq {s t : N.Switching} {r u : V} (h : N.AgreeOff s t r)
    (hru : N.Reach s r u) : N.switchedCluster s u = N.switchedCluster t u := by
  have hru' := N.replay_below h .refl hru
  exact Set.ext fun _ => ⟨N.replay_below h hru, N.replay_below (N.agreeOff_symm h) hru'⟩

private theorem replay_or_through {s t : N.Switching} {r u v : V} (h : N.AgreeOff s t r)
    (p : N.Reach s u v) : N.Reach t u v ∨ N.Reach s r v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail a b _ hab ih =>
    by_cases hb : b = r
    · exact Or.inr (hb ▸ .refl)
    · exact ih.elim (fun q => Or.inl (q.tail ((h a b hb).mp hab))) (fun q => Or.inr (q.tail hab))

private theorem outside_eq {s t : N.Switching} {r : V} (h : N.AgreeOff s t r) (u : V) :
    N.switchedCluster s u \ N.switchedCluster s r =
      N.switchedCluster t u \ N.switchedCluster s r := by
  have hr := N.below_eq h (.refl : N.Reach s r r)
  ext x
  constructor
  · rintro ⟨hx, ha⟩
    exact ⟨(N.replay_or_through h hx).resolve_right ha, ha⟩
  · rintro ⟨hx, ha⟩
    have ha' : x ∉ N.switchedCluster t r := hr ▸ ha
    exact ⟨(N.replay_or_through (N.agreeOff_symm h) hx).resolve_right ha', ha⟩

private theorem ancestors_comparable (s : N.Switching) {a b z : V}
    (ha : N.Reach s a z) (hb : N.Reach s b z) : N.Reach s a b ∨ N.Reach s b a := by
  have hu : Relator.RightUnique (Function.swap (N.switchedDigraph s).Adj) := by
    intro u p q hp hq
    have hnr : u ≠ N.root := fun he => N.not_transGen_root p (he ▸ .single (N.switched_le s hp))
    obtain ⟨w, _, hw⟩ := N.unique_parent s hnr
    exact (hw p hp).trans (hw q hq).symm
  rcases Relation.ReflTransGen.total_of_right_unique hu (Relation.reflTransGen_swap.mpr ha)
    (Relation.reflTransGen_swap.mpr hb) with h | h
  · exact Or.inr (Relation.reflTransGen_swap.mp h)
  · exact Or.inl (Relation.reflTransGen_swap.mp h)

private theorem subcluster_retained {s t : N.Switching} {r : V} (h : N.AgreeOff s t r)
    {B : Set X} (hB : B ⊆ N.switchedCluster s r) (hm : B ∈ N.displayedClusters s) :
    B ∈ N.displayedClusters t := by
  obtain ⟨hne, u, rfl⟩ := hm
  obtain ⟨x, hx⟩ := hne
  refine ⟨⟨x, hx⟩, ?_⟩
  rcases N.ancestors_comparable s hx (hB hx) with hur | hru
  · refine ⟨r, (N.below_eq h (.refl : N.Reach s r r)).symm.trans ?_⟩
    exact Set.Subset.antisymm (fun _ hy => hur.trans hy) hB
  · exact ⟨u, (N.below_eq h hru).symm⟩

private theorem prune_subset {s t : N.Switching} {r : V} (h : N.AgreeOff s t r) :
    prunedClusters (N.displayedClusters s) (N.switchedCluster s r) ⊆
      prunedClusters (N.displayedClusters t) (N.switchedCluster s r) := by
  rintro B ⟨hne, _, ⟨_, v, rfl⟩, rfl⟩
  have he := N.outside_eq h v
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ N.switchedCluster t v \ N.switchedCluster s r := he ▸ hx
  exact ⟨⟨x, hx⟩, _, ⟨⟨x, hx'.1⟩, v, rfl⟩, he.symm⟩

private theorem spr_of_agreeOff {s t : N.Switching} {r : V} (h : N.AgreeOff s t r)
    (hne : N.displayedClusters s ≠ N.displayedClusters t) :
    (clusterSPRGraph (Set.range N.displayedClusters)).Adj
      ⟨_, Set.mem_range_self s⟩ ⟨_, Set.mem_range_self t⟩ := by
  let A := N.switchedCluster s r
  have hr : A = N.switchedCluster t r := N.below_eq h .refl
  have hA : A.Nonempty := by
    by_contra hempty
    have h0 : N.switchedCluster s r = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have hall (u : V) : N.switchedCluster s u = N.switchedCluster t u := by
      simpa only [h0, Set.sdiff_empty] using N.outside_eq h u
    exact hne (Set.ext fun B => by simp only [displayedClusters, Set.mem_ofPred_eq, hall])
  refine ⟨fun e => hne (congrArg Subtype.val e), A, ⟨hA, r, rfl⟩, ⟨hA, r, hr.symm⟩,
    fun _ hB => ⟨N.subcluster_retained h hB, N.subcluster_retained (N.agreeOff_symm h) (hr ▸ hB)⟩,
    Set.Subset.antisymm (N.prune_subset h) ?_⟩
  simpa only [hr] using N.prune_subset (N.agreeOff_symm h)

private theorem switch_agreeOff {s t : N.Switching} (r : N.Reticulation)
    (hoff : ∀ j, j ≠ r → s j = t j) : N.AgreeOff s t r.1 := by
  intro u v hv
  have he (hr : Nat.card {e // N.tgt e = v} = 2) : s ⟨v, hr⟩ = t ⟨v, hr⟩ :=
    hoff _ (fun h => hv (congrArg Subtype.val h))
  change (∃ e, _ ∧ _ ∧ ∀ h, e = (s ⟨v, h⟩).1) ↔ ∃ e, _ ∧ _ ∧ ∀ h, e = (t ⟨v, h⟩).1
  simp only [he]

/-- In a finite rooted binary network let `s` and `t` be switchings whose chosen arcs agree away
from one reticulation `r`. If their displayed cluster families differ, they are adjacent in the
prune-and-regraft graph on all displayed families. This does not require a maximum display set.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Lemma 3.1. -/
theorem displayedClusters_adj_of_switch {s t : N.Switching} (r : N.Reticulation)
    (hoff : ∀ j, j ≠ r → s j = t j) (hne : N.displayedClusters s ≠ N.displayedClusters t) :
    (clusterSPRGraph (Set.range N.displayedClusters)).Adj
      ⟨_, Set.mem_range_self s⟩ ⟨_, Set.mem_range_self t⟩ := by
  exact N.spr_of_agreeOff (N.switch_agreeOff r hoff) hne

private theorem unique_entering {s : N.Switching} {p q v : V}
    (hp : (N.switchedDigraph s).Adj p v) (hq : (N.switchedDigraph s).Adj q v) : p = q := by
  have hv : v ≠ N.root := fun he => N.not_transGen_root p (he ▸ .single (N.switched_le s hp))
  obtain ⟨u, _, hu⟩ := N.unique_parent s hv
  exact (hu p hp).trans (hu q hq).symm

private theorem child_cases {p a b c : V} (ha : N.toDigraph.Adj p a) (hb : N.toDigraph.Adj p b)
    (hc : N.toDigraph.Adj p c) (hne : a ≠ b) : c = a ∨ c = b := by
  classical
  let f := fun e : {e // N.src e = p} => N.tgt e.1
  have hmem {v : V} (h : N.toDigraph.Adj p v) : v ∈ Set.range f := by
    obtain ⟨e, he, h'⟩ := h
    exact ⟨⟨e, he⟩, h'⟩
  have hsize : (Set.range f).ncard ≤ 2 := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))).trans
      (N.outdeg_le_two p)
  by_contra! h
  exact (not_lt_of_ge hsize) ((Set.two_lt_ncard_iff (Set.finite_range f)).mpr
    ⟨a, b, c, hmem ha, hmem hb, hmem hc, hne, Ne.symm h.1, Ne.symm h.2⟩)

private theorem unary_cluster {s : N.Switching} {u v : V} (h : (N.switchedDigraph s).Adj u v)
    (hu : ∀ w, (N.switchedDigraph s).Adj u w → w = v) :
    N.switchedCluster s u = N.switchedCluster s v := by
  ext x
  constructor
  · intro hx
    rcases Relation.ReflTransGen.cases_head hx with he | ⟨w, hw, hwx⟩
    · obtain ⟨e, hsrc, _⟩ := N.switched_le s h
      exact (N.src_ne_leaf x e (hsrc.trans he)).elim
    · exact hu w hw ▸ hwx
  · exact fun hx => Relation.ReflTransGen.head h hx

private theorem switched_ne {s : N.Switching} {a b : V} (h : (N.switchedDigraph s).Adj a b) :
    a ≠ b := by
  rintro rfl
  exact N.isAcyclic a (.single (N.switched_le s h))

/-- **Switching across a triangle does not change the displayed tree.** Let `s` and `t` be
switchings of a finite rooted binary network agreeing at every reticulation except possibly `r`.
Let `p` and `q` be distinct vertices. Suppose `s` retains `p → q` and `p → r`, and `t` retains
`q → r`. Then their displayed cluster families are identical. Other reticulations may be present.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, triangle removal before Observation 5.2. -/
theorem displayedClusters_eq_of_triangle {s t : N.Switching} (r : N.Reticulation) {p q : V}
    (hoff : ∀ j, j ≠ r → s j = t j) (hp : (N.switchedDigraph s).Adj p q)
    (hs : (N.switchedDigraph s).Adj p r.1) (ht : (N.switchedDigraph t).Adj q r.1) :
    N.displayedClusters s = N.displayedClusters t := by
  have hpq := N.switched_ne hp
  have hqr := N.switched_ne ht
  have hoff' := N.switch_agreeOff r hoff
  have hp' := (hoff' p q hqr).mp hp
  have srcNe (v : V) (h : (N.switchedDigraph t).Adj q v) (x : X) : q ≠ N.leaf x := by
    obtain ⟨e, he, _⟩ := N.switched_le t h
    exact fun hx => N.src_ne_leaf x e (he.trans hx)
  have inc {a b : V} (h : N.Reach s a b) : N.Reach t a b := by
    apply Relation.reflTransGen_closed _ _ _ h
    intro u v huv
    by_cases hv : v = r.1
    · subst v
      rw [N.unique_entering huv hs]
      exact (Relation.ReflTransGen.single hp').tail ht
    · exact .single ((hoff' u v hv).mp huv)
  have back {a b : V} (ha : a ≠ q) (h : N.Reach t a b) : N.Reach s a b := by
    induction h with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      by_cases hv : v = r.1
      · subst v
        have hu := N.unique_entering huv ht
        subst u
        rcases ih.cases_tail with he | ⟨w, haw, hw⟩
        · exact (ha he.symm).elim
        · exact (N.unique_entering hw hp ▸ haw).tail hs
      · exact ih.tail ((hoff' u v hv).mpr huv)
  have agree {a : V} (ha : a ≠ q) : N.switchedCluster s a = N.switchedCluster t a :=
    Set.ext fun _ => ⟨inc, back ha⟩
  have tpq : N.switchedCluster t p = N.switchedCluster t q := by
    apply N.unary_cluster hp'
    intro w hw
    rcases N.child_cases (N.switched_le s hp) (N.switched_le s hs) (N.switched_le t hw) hqr with
      he | he
    · exact he
    · exact (hpq (N.unique_entering (he ▸ hw) ht)).elim
  have hno : ¬ (N.switchedDigraph s).Adj q r.1 := fun h => hpq (N.unique_entering hs h)
  ext C
  constructor
  · rintro ⟨hne, u, rfl⟩
    refine ⟨hne, ?_⟩
    by_cases hu : u = q
    · subst u
      obtain ⟨x, hx⟩ := hne
      rcases Relation.ReflTransGen.cases_head hx with he | ⟨w, hw, _⟩
      · exact (srcNe _ ht x he).elim
      · have hwr : w ≠ r.1 := fun e => hno (e ▸ hw)
        have hqw : N.switchedCluster s q = N.switchedCluster s w := by
          apply N.unary_cluster hw
          intro z hz
          exact (N.child_cases (N.switched_le s hw) (N.switched_le t ht) (N.switched_le s hz)
            hwr).resolve_right (fun e => hno (e ▸ hz))
        exact ⟨w, (hqw.trans (agree (Ne.symm (N.switched_ne hw)))).symm⟩
    · exact ⟨u, (agree hu).symm⟩
  · rintro ⟨hne, u, rfl⟩
    refine ⟨hne, ?_⟩
    by_cases hu : u = q
    · exact ⟨p, (agree hpq).trans (hu ▸ tpq)⟩
    · exact ⟨u, agree hu⟩

open SimpleGraph

/-- For a finite rooted binary network with `k` reticulations, suppose there are exactly `2 ^ k`
distinct displayed cluster families. A vertex-bijective graph homomorphism from `Q_k` to their
prune-and-regraft graph then gives a spanning cube. Extra edges are not excluded.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Theorem 4.1. -/
theorem exists_spanningCube_of_maximum
    (hmax : (Set.range N.displayedClusters).ncard = 2 ^ Nat.card N.Reticulation) :
    ∃ f : hypercubeGraph (Nat.card N.Reticulation) →g
      clusterSPRGraph (Set.range N.displayedClusters), Function.Bijective f := by
  classical
  let _ := Fintype.ofFinite N.Reticulation
  let idx : N.Reticulation ≃ Fin (Nat.card N.Reticulation) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let arc (r : N.Reticulation) : Bool ≃ {e // N.tgt e = r.1} := by
    let _ := Fintype.ofFinite {e // N.tgt e = r.1}
    exact Fintype.equivOfCardEq (by rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, r.2])
  let code : (Fin (Nat.card N.Reticulation) → Bool) ≃ N.Switching :=
    (idx.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.piCongrRight arc)
  have hi := N.maximum_displayedClusters_iff.mp hmax
  let f : hypercubeGraph (Nat.card N.Reticulation) →g
      clusterSPRGraph (Set.range N.displayedClusters) := {
    toFun := fun w => Set.rangeFactorization N.displayedClusters (code w)
    map_rel' := by
      intro x y h
      obtain ⟨i, hbit, huniq⟩ := (hypercubeGraph_adj _ _ _).mp h
      apply N.displayedClusters_adj_of_switch (idx.symm i)
      · intro j hj
        change arc j (x (idx j)) = arc j (y (idx j))
        apply congrArg
        exact not_ne_iff.mp (fun hne => hj (idx.eq_symm_apply.mpr (huniq _ hne)))
      · exact fun he => hbit (congrFun (code.injective (hi he)) i) }
  exact ⟨f, (Set.rangeFactorization_bijective.mpr hi).comp code.bijective⟩

open Classical in
/-- If a finite rooted binary network has `k ≥ 2` reticulations and exactly `2 ^ k` distinct
displayed cluster families, their prune-and-regraft graph contains a genuine Hamilton cycle.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Theorem 4.1, last assertion. -/
theorem exists_hamiltonCycle_of_maximum (hk : 2 ≤ Nat.card N.Reticulation)
    (hmax : (Set.range N.displayedClusters).ncard = 2 ^ Nat.card N.Reticulation) :
    ∃ a, ∃ p : (clusterSPRGraph (Set.range N.displayedClusters)).Walk a a,
      p.IsHamiltonianCycle := by
  obtain ⟨f, hf⟩ := N.exists_spanningCube_of_maximum hmax
  have hsize : 4 ≤ 2 ^ Nat.card N.Reticulation := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨a, p, hp⟩ := hypercubeGraph_isHamiltonian hk (by simpa using (by omega :
    2 ^ Nat.card N.Reticulation ≠ 1))
  exact ⟨f a, p.map f, hp.map hf⟩

/-- For a finite rooted binary network with at most one reticulation, its prune-and-regraft graph
on displayed cluster families is isomorphic to a hypercube of dimension zero or one. The
dimension need not equal the number of reticulations: a triangle can give only one family.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§3–5; derived here from Lemma 3.1. -/
theorem exists_iso_hypercube_of_atMostOne (hk : Nat.card N.Reticulation ≤ 1) :
    ∃ m ≤ 1, Nonempty (hypercubeGraph m ≃g clusterSPRGraph (Set.range N.displayedClusters)) := by
  classical
  let k := Nat.card N.Reticulation
  let P := Set.range N.displayedClusters
  have hpos : 0 < Nat.card N.Switching := N.card_switching ▸ Nat.two_pow_pos _
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp hpos).1
  have hP : P.Nonempty := ⟨_, Set.mem_range_self s⟩
  by_cases hmax : P.ncard = 2 ^ k
  · obtain ⟨f, hf⟩ := N.exists_spanningCube_of_maximum hmax
    refine ⟨k, hk, ⟨{ toEquiv := Equiv.ofBijective f hf, map_rel_iff' := ?_ }⟩⟩
    intro x y
    refine ⟨fun he => ?_, f.map_adj⟩
    have hne : x ≠ y := fun h => he.ne (congrArg f h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine (hypercubeGraph_adj _ _ _).mpr ⟨i, hi, fun j _ => Fin.ext ?_⟩
    have hi' := i.isLt
    have hj' := j.isLt
    change k ≤ 1 at hk
    omega
  · have hb := N.ncard_displayedClusters_le
    change P.ncard ≤ 2 ^ k at hb
    have hle : 2 ^ k ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hfinite : P.Finite := Set.finite_range _
    have h₁ : P.ncard = 1 := by
      have := (Set.ncard_pos hfinite).mpr hP
      omega
    have hs : Subsingleton P := (Nat.card_eq_one_iff_unique.mp
      ((Nat.card_coe_set_eq P).trans h₁)).1
    let e : (Fin 0 → Bool) ≃ P := ⟨fun _ => ⟨_, Set.mem_range_self s⟩, fun _ => Fin.elim0,
      fun _ => Subsingleton.elim _ _, fun _ => hs.elim _ _⟩
    refine ⟨0, by decide, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
    intro x y
    rw [Subsingleton.elim x y]
    simp

/-- For any switching of a finite rooted binary network, the cluster at the leaf labelled `x`
is the singleton `{x}`: a retained path starting at a leaf has length zero.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 (leaf clusters). -/
theorem switchedCluster_leaf (s : N.Switching) (x : X) :
    N.switchedCluster s (N.leaf x) = {x} := by
  ext y
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with he | ⟨_, ⟨e, he, _⟩, _⟩
    · exact (N.leaf_injective he).symm
    · exact (N.src_ne_leaf x e he).elim
  · rintro rfl
    exact .refl

private theorem split_cluster (s : N.Switching) (u : V) {x y : X} (hxy : x ≠ y) :
    x ∈ N.switchedCluster s u → y ∈ N.switchedCluster s u →
    ∃ A ∈ N.displayedClusters s, ∃ B ∈ N.displayedClusters s,
      Disjoint A B ∧ A ∪ B = N.switchedCluster s u := by
  induction u using N.wellFounded_flip_adj.induction with
  | h u ih =>
    intro hx hy
    by_cases hun : ∃ a, (N.switchedDigraph s).Adj u a ∧
        N.switchedCluster s u = N.switchedCluster s a
    · obtain ⟨a, ha, he⟩ := hun
      rw [he] at hx hy ⊢
      exact ih a (N.switched_le s ha) hx hy
    have first {z : X} (hz : z ∈ N.switchedCluster s u) :
        ∃ a, (N.switchedDigraph s).Adj u a ∧ z ∈ N.switchedCluster s a := by
      rcases Relation.ReflTransGen.cases_head hz with rfl | h
      · rw [N.switchedCluster_leaf] at hx hy
        exact (hxy (hx.trans hy.symm)).elim
      · exact h
    obtain ⟨a, ha, hax⟩ := first hx
    have hac : N.switchedCluster s a ⊆ N.switchedCluster s u := fun _ h => h.head ha
    have hns : ¬ N.switchedCluster s u ⊆ N.switchedCluster s a :=
      fun h => hun ⟨a, ha, Set.Subset.antisymm h hac⟩
    obtain ⟨w, hw, haw⟩ := Set.not_subset.mp hns
    obtain ⟨b, hb, hbw⟩ := first hw
    have hab : a ≠ b := fun he => haw (he ▸ hbw)
    have separate {v v' : V} (h₁ : (N.switchedDigraph s).Adj u v)
        (h₂ : (N.switchedDigraph s).Adj u v') (hne : v ≠ v') (h : N.Reach s v v') : False := by
      rcases h.cases_tail with he | ⟨t, hvt, ht⟩
      · exact hne he.symm
      · have he := N.unique_entering ht h₂
        subst t
        exact N.isAcyclic u (Relation.TransGen.mono (fun _ _ e => N.switched_le s e) _ _
          ((Relation.TransGen.single h₁).trans_left hvt))
    refine ⟨_, ⟨⟨x, hax⟩, a, rfl⟩, _, ⟨⟨w, hbw⟩, b, rfl⟩, ?_, ?_⟩
    · exact Set.disjoint_left.mpr fun _ h₁ h₂ => (N.ancestors_comparable s h₁ h₂).elim
        (separate ha hb hab) (separate hb ha hab.symm)
    · have hbc : N.switchedCluster s b ⊆ N.switchedCluster s u := fun _ h => h.head hb
      apply Set.Subset.antisymm (Set.union_subset hac hbc)
      intro z hz
      obtain ⟨c, hc, hcz⟩ := first hz
      rcases N.child_cases (N.switched_le s ha) (N.switched_le s hb) (N.switched_le s hc) hab with
        rfl | rfl
      · exact Or.inl hcz
      · exact Or.inr hcz

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

open Classical in
/-- For a switching of a finite rooted binary network on a finite nonempty taxon set, the
nonempty leaf clusters form a binary hierarchy: they contain the full set and all singletons,
are pairwise nested or disjoint, and each nonsingleton is the disjoint union of two clusters.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3 (displayed tree after suppression);
C. Semple and M. Steel, *Phylogenetics* (2003), §3.1 (hierarchies and rooted trees). -/
theorem isBinaryHierarchy_displayedClusters [Fintype X] [DecidableEq X] [Nonempty X]
    (s : N.Switching) : IsBinaryHierarchy Finset.univ
      (Finset.univ.filter fun C : Finset X => (C : Set X) ∈ N.displayedClusters s) := by
  classical
  simp only [IsBinaryHierarchy, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun C hC => ⟨hC.1, Finset.subset_univ C⟩, ?_, ?_, ?_⟩
  · rw [Finset.coe_univ]
    exact ⟨Set.univ_nonempty, N.root, N.switchedCluster_root s⟩
  · intro x
    simpa using (show ({x} : Set X) ∈ N.displayedClusters s from
      ⟨Set.singleton_nonempty x, N.leaf x, N.switchedCluster_leaf s x⟩)
  · rintro C ⟨_, u, hu⟩ D ⟨_, v, hv⟩
    by_cases hcd : Disjoint C D
    · exact Or.inr (Or.inr hcd)
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp hcd
    have hux : x ∈ N.switchedCluster s u := hu.symm ▸ hx
    have hvx : x ∈ N.switchedCluster s v := hv.symm ▸ hy
    rcases N.ancestors_comparable s hux hvx with h | h
    · exact Or.inr (Or.inl (show (D : Set X) ⊆ C by rw [← hu, ← hv]; exact fun _ p => h.trans p))
    · exact Or.inl (show (C : Set X) ⊆ D by rw [← hu, ← hv]; exact fun _ p => h.trans p)
  · rintro C ⟨_, u, hu⟩ hc
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
    obtain ⟨A, hA, B, hB, hd, he⟩ := N.split_cluster s u hxy (hu.symm ▸ hx) (hu.symm ▸ hy)
    refine ⟨A.toFinset, by simpa using hA, B.toFinset, by simpa using hB, ?_, ?_⟩
    · simpa using hd
    · apply Finset.coe_injective
      simpa using he.trans hu

private abbrev vertex (v : V) : N.toGraph.vertexSet := ⟨v, trivial⟩

private theorem undirected_adj {a b : V} (h : N.toDigraph.Adj a b) :
    N.toGraph.toSimpleGraph.Adj (N.vertex a) (N.vertex b) := by
  refine ⟨?_, ?_⟩
  · exact fun he => N.isAcyclic a (.single (show N.toDigraph.Adj a a by
      simpa only [← show a = b from congrArg Subtype.val he] using h))
  · obtain ⟨e, he, he'⟩ := h
    exact ⟨e, Or.inl ⟨he, he'⟩⟩

/-- Let `u → v` be an arc of a finite rooted binary network whose underlying undirected edge is a
bridge. The cluster below `v` is independent of every reticulation choice: a label belongs to it
exactly when its leaf is reachable from `v` after the undirected bridge is deleted.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3 and proof of Lemma 5.5;
the bridge formulation is derived here. -/
theorem switchedCluster_eq_bridgeSide {u v : V} (huv : N.toDigraph.Adj u v)
    (hb : N.toGraph.toSimpleGraph.IsBridge s(⟨u, trivial⟩, ⟨v, trivial⟩)) (s : N.Switching) :
    N.switchedCluster s v = {x | (N.toGraph.toSimpleGraph.deleteEdges
      {s(⟨u, trivial⟩, ⟨v, trivial⟩)}).Reachable ⟨v, trivial⟩ ⟨N.leaf x, trivial⟩} := by
  let G := N.toGraph.toSimpleGraph
  let e := s(N.vertex u, N.vertex v)
  let side (w : V) := (G.deleteEdges {e}).Reachable (N.vertex v) (N.vertex w)
  have hv : side v := .rfl
  have hu : ¬ side u := fun h => (SimpleGraph.isBridge_iff.mp hb) h.symm
  have cross {a b : V} (h : N.toDigraph.Adj a b) : a = u ∧ b = v ∨ (side a ↔ side b) := by
    by_cases he : s(N.vertex a, N.vertex b) = e
    · rcases (Sym2.eq.trans Sym2.rel_iff).mp he with h' | h'
      · exact Or.inl ⟨congrArg Subtype.val h'.1, congrArg Subtype.val h'.2⟩
      · have ha : a = v := congrArg Subtype.val h'.1
        have hbb : b = u := congrArg Subtype.val h'.2
        subst a b
        exact (N.isAcyclic u ((Relation.TransGen.single huv).tail h)).elim
    · have hedge : (G.deleteEdges {e}).Adj (N.vertex a) (N.vertex b) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨N.undirected_adj h, he⟩
      exact Or.inr ⟨fun ha => ha.trans hedge.reachable, fun hbb => hbb.trans hedge.reachable.symm⟩
  have closed {a b : V} (h : N.toDigraph.Adj a b) : side a → side b := by
    rcases cross h with ⟨rfl, rfl⟩ | hh
    · exact fun _ => hv
    · exact hh.mp
  have stays {a b : V} (p : Relation.ReflTransGen N.toDigraph.Adj a b) (ha : side a) : side b := by
    induction p with
    | refl => exact ha
    | tail _ h ih => exact closed h ih
  have hroot : ¬ side N.root := fun hr => hu (stays (N.reflTransGen_root u) hr)
  have enter {b : V} (p : N.Reach s N.root b) : side b → N.Reach s v b := by
    induction p with
    | refl => exact fun hr => (hroot hr).elim
    | @tail a b _ h ih =>
      intro hbb
      rcases cross (N.switched_le s h) with ⟨_, he⟩ | h'
      · exact he ▸ .refl
      · exact (ih (h'.mpr hbb)).tail h
  ext x
  exact ⟨fun hx => stays (Relation.ReflTransGen.mono (fun _ _ h => N.switched_le s h) _ _ hx) hv,
    enter ((N.switchedDigraph_isRootedTree s).2.2.2 (N.leaf x))⟩

/-- A finite rooted binary network is **tree-child** if every vertex other than a labelled leaf
has a child of indegree one. Such a child is either a tree vertex or a leaf.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2, phylogenetic network classes. -/
def IsTreeChild : Prop := ∀ v, v ∉ Set.range N.leaf →
  ∃ w, N.toDigraph.Adj v w ∧ Nat.card {e // N.tgt e = w} = 1

/-- In a finite rooted binary tree-child network, each vertex `v` has at least one labelled
descendant which is still below `v` in *every* switching. Follow indegree-one children until
a leaf is reached; none of the arcs so traversed can be switched off.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3; derived here from tree-childness. -/
theorem IsTreeChild.exists_persistent_leaf {N : RootedBinaryNetwork X V E} (hN : N.IsTreeChild)
    (v : V) : ∃ x, ∀ s, x ∈ N.switchedCluster s v := by
  induction v using N.wellFounded_flip_adj.induction with
  | h v ih =>
    by_cases hv : v ∈ Set.range N.leaf
    · obtain ⟨x, rfl⟩ := hv
      exact ⟨x, fun _ => .refl⟩
    obtain ⟨w, hw, hcard⟩ := hN v hv
    obtain ⟨x, hx⟩ := ih w hw
    obtain ⟨e, he, he'⟩ := hw
    exact ⟨x, fun s => (hx s).head ⟨e, he, he', fun h => by omega⟩⟩

private theorem ancestor_full {s : N.Switching} {a b : V} (h : N.Reach s a b) :
    Relation.ReflTransGen N.toDigraph.Adj a b :=
  Relation.ReflTransGen.mono (fun _ _ h => N.switched_le s h) _ _ h

private theorem switched_incoming (s : N.Switching) (r : N.Reticulation) :
    (N.switchedDigraph s).Adj (N.src (s r).1) r.1 :=
  ⟨(s r).1, rfl, (s r).2, fun _ => rfl⟩

private theorem disjoint_switching_of_incomparable {p q : V}
    (hpq : ¬ Relation.ReflTransGen N.toDigraph.Adj p q)
    (hqp : ¬ Relation.ReflTransGen N.toDigraph.Adj q p) (s : N.Switching) :
    Disjoint (N.switchedCluster s p) (N.switchedCluster s q) := by
  intro A hA hB x hx
  exact (N.ancestors_comparable s (hA hx) (hB hx)).elim
    (fun h => hpq (N.ancestor_full h)) (fun h => hqp (N.ancestor_full h))

/-- Let two switchings of a finite rooted binary tree-child network choose incomparable parents
of the same reticulation: neither chosen parent reaches the other in the original network.
Their displayed trees have different cluster families, even if the switchings differ elsewhere.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3, maximum display sets of normal
networks; the local criterion is derived here using three persistent descendant leaves. -/
theorem displayedClusters_ne_of_incomparable_parents (hN : N.IsTreeChild) (s t : N.Switching)
    (r : N.Reticulation)
    (hpq : ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src (s r).1) (N.src (t r).1))
    (hqp : ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src (t r).1) (N.src (s r).1)) :
    N.displayedClusters s ≠ N.displayedClusters t := by
  let p := N.src (s r).1
  let q := N.src (t r).1
  obtain ⟨x, hx⟩ := hN.exists_persistent_leaf p
  obtain ⟨y, hy⟩ := hN.exists_persistent_leaf q
  obtain ⟨z, hz⟩ := hN.exists_persistent_leaf r.1
  have hsp : z ∈ N.switchedCluster s p := (hz s).head (N.switched_incoming s r)
  have htq : z ∈ N.switchedCluster t q := (hz t).head (N.switched_incoming t r)
  intro he
  have hmem : N.switchedCluster t q ∈ N.displayedClusters s :=
    he ▸ (show N.switchedCluster t q ∈ N.displayedClusters t from ⟨⟨z, htq⟩, q, rfl⟩)
  obtain ⟨_, w, hw⟩ := hmem
  rcases N.ancestors_comparable s hsp (show z ∈ N.switchedCluster s w from hw.symm ▸ htq) with
    h | h
  · have hsy : y ∈ N.switchedCluster s w := hw.symm ▸ hy t
    exact Set.disjoint_left.mp (N.disjoint_switching_of_incomparable hpq hqp s) (h.trans hsy) (hy s)
  · have hsx : x ∈ N.switchedCluster s w := h.trans (hx s)
    exact Set.disjoint_left.mp (N.disjoint_switching_of_incomparable hpq hqp t) (hx t) (hw ▸ hsx)

private abbrev underlyingEdge (e : E) := s(N.vertex (N.src e), N.vertex (N.tgt e))

private def switchedUndirected (s : N.Switching) : SimpleGraph N.toGraph.vertexSet :=
  SimpleGraph.fromRel (fun a b => (N.switchedDigraph s).Adj a.1 b.1)

private theorem switchedUndirected_le (s : N.Switching) :
    N.switchedUndirected s ≤ N.toGraph.toSimpleGraph := by
  rintro a b h
  rw [switchedUndirected, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact N.undirected_adj (N.switched_le s h)
  · exact (N.undirected_adj (N.switched_le s h)).symm

private theorem switchedUndirected_reachable (s : N.Switching) (a b : V) :
    (N.switchedUndirected s).Reachable (N.vertex a) (N.vertex b) := by
  have fromRoot (v : V) : (N.switchedUndirected s).Reachable (N.vertex N.root) (N.vertex v) := by
    induction (N.switchedDigraph_isRootedTree s).2.2.2 v with
    | refl => exact .rfl
    | @tail i j _ hij ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      rw [switchedUndirected, SimpleGraph.fromRel_adj]
      exact ⟨fun e => N.switched_ne hij (congrArg Subtype.val e), .inl hij⟩
  exact (fromRoot a).symm.trans (fromRoot b)

private theorem missing_edge {s : N.Switching} {r : N.Reticulation}
    (hn : Function.Injective (fun e => (N.src e, N.tgt e))) (e : {e // N.tgt e = r.1})
    (he : e ≠ s r) : N.underlyingEdge e.1 ∉ (N.switchedUndirected s).edgeSet := by
  intro h
  have hadj := ((N.switchedUndirected s).mem_edgeSet.mp h)
  rw [switchedUndirected, SimpleGraph.fromRel_adj] at hadj
  obtain h | h := hadj.2
  · obtain ⟨f, hs, ht, hchosen⟩ := h
    have hfe : f = e.1 := hn (Prod.ext hs ht)
    have chosen : e.1 = (s r).1 := by
      subst f
      obtain ⟨e, heq⟩ := e
      obtain ⟨v, hv⟩ := r
      dsimp at heq
      subst v
      exact hchosen hv
    exact he (Subtype.ext chosen)
  · exact N.isAcyclic (N.src e.1) <| (Relation.TransGen.single
      (show N.toDigraph.Adj (N.src e.1) (N.tgt e.1) from ⟨e.1, rfl, rfl⟩)).tail (N.switched_le s h)

private theorem cycle_of_missing {s : N.Switching} {r : N.Reticulation}
    (hn : Function.Injective (fun e => (N.src e, N.tgt e))) (e : {e // N.tgt e = r.1})
    (he : e ≠ s r) : ∃ p : N.toGraph.toSimpleGraph.Walk (N.vertex (N.src e.1)) _,
      p.IsCycle ∧ N.underlyingEdge e.1 ∈ p.edges ∧
      ∀ d ∈ p.edges, d = N.underlyingEdge e.1 ∨ d ∈ (N.switchedUndirected s).edgeSet := by
  exact exists_cycle_with_only_missingEdge (N.switchedUndirected_le s)
    (N.undirected_adj (show N.toDigraph.Adj (N.src e.1) (N.tgt e.1) from ⟨e.1, rfl, rfl⟩))
    (fun h => N.missing_edge hn e he ((N.switchedUndirected s).mem_edgeSet.mpr h))
    (N.switchedUndirected_reachable s _ _)

private theorem other_arc (r : N.Reticulation) (e : {e // N.tgt e = r.1}) :
    ∃ f : {e // N.tgt e = r.1}, f ≠ e := ((Nat.card_eq_two_iff' e).mp r.2).exists

private theorem switching_nonempty : Nonempty N.Switching :=
  (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1

private theorem underlyingEdge_injective (hn : Function.Injective (fun e => (N.src e, N.tgt e))) :
    Function.Injective N.underlyingEdge := by
  intro e f h
  rcases (Sym2.eq.trans Sym2.rel_iff).mp h with h | h
  · exact hn (Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2))
  · have h₁ : N.src e = N.tgt f := congrArg Subtype.val h.1
    have h₂ : N.tgt e = N.src f := congrArg Subtype.val h.2
    exact (N.acyclic (N.src e) ((Relation.TransGen.single
      (show N.toDigraph.Adj (N.src e) (N.tgt e) from ⟨e, rfl, rfl⟩)).tail
        ⟨f, h₂.symm, h₁.symm⟩)).elim

/-- In a finite rooted binary level-1 network, two reticulations on the same underlying simple
cycle are the same vertex. To distinguish the cycles of two different reticulations, take one
switching and add back each missing incoming arc separately. Each new cycle omits the other arc.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, the unique reticulation of a cycle. -/
theorem IsLevelOne.eq_reticulation_of_mem_cycle {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne)
    {a} {p : N.toGraph.toSimpleGraph.Walk a a} (hp : p.IsCycle) (r t : N.Reticulation)
    (hr : (⟨r.1, trivial⟩ : N.toGraph.vertexSet) ∈ p.support)
    (ht : (⟨t.1, trivial⟩ : N.toGraph.vertexSet) ∈ p.support) : r = t := by
  obtain ⟨s⟩ := N.switching_nonempty
  obtain ⟨e, he⟩ := N.other_arc r (s r)
  obtain ⟨f, hf⟩ := N.other_arc t (s t)
  obtain ⟨c, hc, hec, hrest⟩ := N.cycle_of_missing hN.1 e he
  obtain ⟨d, hd, hfd, _⟩ := N.cycle_of_missing hN.1 f hf
  have hrc : N.vertex r.1 ∈ c.support :=
    (congrArg (fun v => N.vertex v ∈ c.support) e.2).mp (c.snd_mem_support_of_mem_edges hec)
  have htd : N.vertex t.1 ∈ d.support :=
    (congrArg (fun v => N.vertex v ∈ d.support) f.2).mp (d.snd_mem_support_of_mem_edges hfd)
  have hfp := (hN.2 d p hd hp ⟨_, htd, ht⟩ _).mp hfd
  rcases hrest _ ((hN.2 p c hp hc ⟨_, hr, hrc⟩ _).mp hfp) with eq | h
  · have hfe := N.underlyingEdge_injective hN.1 eq
    exact Subtype.ext (e.2.symm.trans ((congrArg N.tgt hfe.symm).trans f.2))
  · exact (N.missing_edge hN.1 f hf h).elim

private theorem cycle_of_incoming (hN : N.IsLevelOne) {r : N.Reticulation}
    (e : {e // N.tgt e = r.1}) : ∃ p : N.toGraph.toSimpleGraph.Walk (N.vertex (N.src e.1)) _,
      p.IsCycle ∧ N.underlyingEdge e.1 ∈ p.edges := by
  classical
  obtain ⟨s⟩ := N.switching_nonempty
  obtain ⟨f, hf⟩ := N.other_arc r e
  let t := Function.update s r f
  have hne : e ≠ t r := by simpa [t] using hf.symm
  obtain ⟨p, hp, he, _⟩ := N.cycle_of_missing hN.1 e hne
  exact ⟨p, hp, he⟩

private theorem retic_of_cycle_child (hN : N.IsLevelOne) {a}
    {p : N.toGraph.toSimpleGraph.Walk a a} (hp : p.IsCycle) (r t : N.Reticulation)
    (hr : N.vertex r.1 ∈ p.support) (e : {e // N.tgt e = t.1})
    (he : N.vertex (N.src e.1) ∈ p.support) : r = t := by
  obtain ⟨c, hc, hem⟩ := N.cycle_of_incoming hN e
  have he' := (hN.2 c p hc hp ⟨_, c.fst_mem_support_of_mem_edges hem, he⟩ _).mp hem
  exact hN.eq_reticulation_of_mem_cycle hp r t hr (e.2 ▸ p.snd_mem_support_of_mem_edges he')

/-- Every finite rooted binary level-1 network is tree-child. If two children of a tree vertex
were reticulations their incoming arcs would place both on the same cycle through the parent;
a reticulation and its only child cannot both be reticulations for the same reason.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §6, running-time proof of Theorem 6.8. -/
theorem IsLevelOne.isTreeChild {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne) :
    N.IsTreeChild := by
  intro u hu
  by_contra! hbad
  have target (e : E) (he : N.src e = u) : Nat.card {f // N.tgt f = N.tgt e} = 2 := by
    have hh : N.toDigraph.Adj u (N.tgt e) := ⟨e, he, rfl⟩
    have hroot : N.tgt e ≠ N.root := fun eq => N.not_transGen_root u (eq ▸ .single hh)
    have hnot := hbad (N.tgt e) hh
    rcases N.degree_cases (N.tgt e) hroot with h | h | h <;> omega
  have case_two (hc : Nat.card {e // N.src e = u} = 2) : False := by
    obtain ⟨⟨e, he⟩, ⟨f, hf⟩, hef, _⟩ := Nat.card_eq_two_iff.mp hc
    let r : N.Reticulation := ⟨N.tgt e, target e he⟩
    let t : N.Reticulation := ⟨N.tgt f, target f hf⟩
    obtain ⟨p, hp, hep⟩ := N.cycle_of_incoming hN (r := r) ⟨e, rfl⟩
    have hu' := p.fst_mem_support_of_mem_edges hep
    have hrt := N.retic_of_cycle_child hN hp r t (p.snd_mem_support_of_mem_edges hep) ⟨f, rfl⟩
      (show N.vertex (N.src f) ∈ p.support by rwa [hf, ← he])
    exact hef (Subtype.ext (hN.1 (Prod.ext (he.trans hf.symm) (congrArg Subtype.val hrt))))
  by_cases hu0 : u = N.root
  · exact case_two (hu0 ▸ N.outdeg_root)
  rcases N.degree_cases u hu0 with leaf | tree | retic
  · exact hu ((N.mem_range_leaf _).mpr leaf)
  · exact case_two tree.2
  · obtain ⟨_, ⟨⟨e, he⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp retic.2
    let r : N.Reticulation := ⟨N.tgt e, target e he⟩
    obtain ⟨p, hp, hpe⟩ := N.cycle_of_incoming hN (r := r) ⟨e, rfl⟩
    have eq := hN.eq_reticulation_of_mem_cycle hp (⟨u, retic.1⟩ : N.Reticulation) r
      ((congrArg (fun v => N.vertex v ∈ p.support) he).mp (p.fst_mem_support_of_mem_edges hpe))
      (p.snd_mem_support_of_mem_edges hpe)
    exact N.isAcyclic u (.single ⟨e, he, (congrArg Subtype.val eq).symm⟩)

section RootedDistance

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- For a finite taxon type `Y` with distinguished root leaf `ρ`, the cluster family of a
`ρ`-augmented binary tree consists of the ordinary taxon sets of all its clusters seen from `ρ`.
The auxiliary label `ρ` belongs to none of these clusters.

Sources: Bordewich and Semple, *On the computational complexity of the rooted subtree prune
and regraft distance* (2005), §2; Döcker, Linz and Semple, arXiv:2211.06549, §2. -/
def rootedClusterFamily (ρ : Y) (T : UnrootedBinaryTree Y) : Set (Set Y) :=
  {A | ∃ C ∈ clusterSet T ρ, (C : Set Y) = A}

private abbrev TripletIn (H : Set (Set Y)) (a b c : Y) :=
  ∃ C ∈ H, a ∈ C ∧ b ∈ C ∧ c ∉ C

private theorem rootedTriplet_iff (T : UnrootedBinaryTree Y) (ρ a b c : Y) :
    Cslib.Bioinformatics.Phylogenetics.Splits.DisplaysQuartet T a b c ρ ↔
      TripletIn (rootedClusterFamily ρ T) a b c := by
  unfold Cslib.Bioinformatics.Phylogenetics.Splits.DisplaysQuartet
  rw [← splitSet_eq_edgeSplits T ρ]
  constructor
  · rintro ⟨C, hC, ha, hb, hc, hρ⟩
    rcases Finset.mem_union.mp hC with h | h
    · exact ⟨C, ⟨C, h, rfl⟩, ha, hb, hc⟩
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
      exact (notMem_of_mem_clusterSet T ρ hD (by simpa using hρ)).elim
  · rintro ⟨_, ⟨C, h, rfl⟩, ha, hb, hc⟩
    exact ⟨C, Finset.mem_union_left _ h, ha, hb, hc, notMem_of_mem_clusterSet T ρ h⟩

private theorem inside_triplet {ρ a b c : Y} {T U : UnrootedBinaryTree Y} {A : Set Y}
    (hA : A ∈ rootedClusterFamily ρ T)
    (hsub : ∀ D ⊆ A, D ∈ rootedClusterFamily ρ T → D ∈ rootedClusterFamily ρ U)
    (ha : a ∈ A) (hc : c ∈ A) (h : TripletIn (rootedClusterFamily ρ T) a b c) :
    TripletIn (rootedClusterFamily ρ U) a b c := by
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨_, ⟨C, hC, rfl⟩, h₁, h₂, h₃⟩ := h
  have hn := (isBinaryHierarchy_clusterSet T ρ).2.2.2.1 C hC A' hA'
  rcases hn with h₄ | h₄ | h₄
  · exact ⟨C, hsub _ h₄ ⟨C, hC, rfl⟩, h₁, h₂, h₃⟩
  · exact (h₃ (h₄ hc)).elim
  · exact (Finset.disjoint_left.mp h₄ h₁ ha).elim

omit [Fintype Y] [DecidableEq Y] in
private theorem outside_triplet {a b c : Y} {H K : Set (Set Y)} {A : Set Y}
    (he : prunedClusters H A = prunedClusters K A) (ha : a ∉ A) (hb : b ∉ A) (hc : c ∉ A)
    (h : TripletIn H a b c) : TripletIn K a b c := by
  obtain ⟨C, hC, h₁, h₂, h₃⟩ := h
  have hw : C \ A ∈ prunedClusters H A := ⟨⟨a, h₁, ha⟩, C, hC, rfl⟩
  rw [he] at hw
  obtain ⟨_, D, hD, hDC⟩ := hw
  have key (z : Y) (hz : z ∉ A) : z ∈ D ↔ z ∈ C := by
    simpa [hz] using Set.ext_iff.mp hDC z
  exact ⟨D, hD, (key a ha).mpr h₁, (key b hb).mpr h₂, fun hz => h₃ ((key c hc).mp hz)⟩

/-- If the cluster families of two rooted binary trees on a finite label type with auxiliary root
leaf `ρ` are adjacent in the prune-and-regraft graph of a family containing both, their rooted
subtree-prune-and-regraft distance is exactly one (not merely at most one).

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 and Theorem 6.8, proof, line 6;
Bordewich and Semple (2005), §2, the rooted agreement-forest representation of an rSPR move. -/
theorem rsprDist_eq_one_of_clusterSPRGraph_adj {ρ : Y} {T U : UnrootedBinaryTree Y}
    {P : Set (Set (Set Y))} {hT : rootedClusterFamily ρ T ∈ P} {hU : rootedClusterFamily ρ U ∈ P}
    (h : (clusterSPRGraph P).Adj ⟨_, hT⟩ ⟨_, hU⟩) : rsprDist ρ T U = 1 := by
  obtain ⟨hne, A, hA, hA', hsub, he⟩ := h
  have hnot : ¬ T.Iso U := by
    intro hTU
    apply hne
    apply Subtype.ext
    simp only [rootedClusterFamily, clusterSet_eq_of_iso hTU ρ]
  obtain ⟨A', hA₀, rfl⟩ := hA
  obtain ⟨A'', hA₁, hcoe⟩ := hA'
  have hsame : A'' = A' := Finset.coe_injective hcoe
  subst A''
  have hroot := notMem_of_mem_clusterSet T ρ hA₀
  have edge {V : UnrootedBinaryTree Y} (hC : A' ∈ clusterSet V ρ) : A' ∈ edgeSplits V := by
    rw [← splitSet_eq_edgeSplits V ρ]; exact Finset.mem_union_left _ hC
  have step : IsRSPRStep ρ T U := by
    refine ⟨A', hroot, edge hA₀, edge hA₁, ?_, ?_⟩
    · intro a ha b hb c hc _
      rw [rootedTriplet_iff, rootedTriplet_iff]
      exact ⟨outside_triplet he (Finset.mem_compl.mp ha) (Finset.mem_compl.mp hb)
        (Finset.mem_compl.mp hc), outside_triplet he.symm (Finset.mem_compl.mp ha)
        (Finset.mem_compl.mp hb) (Finset.mem_compl.mp hc)⟩
    · intro a ha b _ c hc hd
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp at hd
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp at hd
      rw [rootedTriplet_iff, rootedTriplet_iff]
      exact ⟨inside_triplet ⟨A', hA₀, rfl⟩ (fun D hD => (hsub D hD).mp) ha hc,
        inside_triplet ⟨A', hA₁, rfl⟩ (fun D hD => (hsub D hD).mpr) ha hc⟩
  have h1 : RSPRReachIn ρ 1 T U := by
    refine ⟨fun i : Fin 2 => if i = 0 then T else U, rfl, ?_, ?_⟩
    · change (if Fin.last 1 = 0 then T else U).Iso U
      simp only [show Fin.last 1 ≠ 0 by decide, ite_false]
      exact ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact step
  have h0 : ¬ RSPRReachIn ρ 0 T U := by
    rintro ⟨f, rfl, hi, _⟩
    exact hnot hi
  let D : Set ℕ := {k | RSPRReachIn ρ k T U}
  have hmem : sInf D ∈ D := Nat.sInf_mem ⟨1, h1⟩
  have hle : sInf D ≤ 1 := Nat.sInf_le (show 1 ∈ D from h1)
  have hne0 : sInf D ≠ 0 := fun he => h0 (he ▸ hmem : 0 ∈ D)
  change sInf D = 1
  omega

private theorem restriction_mono {ρ : Y} {T U : UnrootedBinaryTree Y} {A B : Finset Y}
    (h : RootedRestrictionsAgree ρ T U B) (hAB : A ⊆ B) : RootedRestrictionsAgree ρ T U A :=
  fun a ha b hb c hc nd => h a (hAB ha) b (hAB hb) c (hAB hc) nd

private theorem moving_cluster {ρ : Y} {T : UnrootedBinaryTree Y} {A : Finset Y}
    (hρ : ρ ∉ A) (hA : A ∈ edgeSplits T) : A ∈ clusterSet T ρ := by
  rw [← splitSet_eq_edgeSplits T ρ] at hA
  rcases Finset.mem_union.mp hA with h | h
  · exact h
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    exact (hρ (Finset.mem_compl.mpr (notMem_of_mem_clusterSet T ρ hD))).elim

/-- Let `T` and `U` be rooted binary trees on the same finite taxon type with auxiliary root leaf
`ρ`. If one rSPR move takes `T` to `U` and `B` is a cluster of `T`, then either all rooted triples
inside `B` agree, or there is a representative `b ∈ B` such that all rooted triples on `Bᶜ ∪ {b}`
agree. Thus a single move cannot change both the interior of a common pendant subtree and the
result of contracting it to a representative, for every choice of representative.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, proof of Lemma 5.5 (common pendant
subtree reduction). The restriction dichotomy is derived here from the two-component cut. -/
theorem isRSPRStep_restriction_dichotomy {ρ : Y} {T U : UnrootedBinaryTree Y} {B : Finset Y}
    (h : IsRSPRStep ρ T U) (hB : B ∈ clusterSet T ρ) :
    RootedRestrictionsAgree ρ T U B ∨
      ∃ b ∈ B, RootedRestrictionsAgree ρ T U (insert b Bᶜ) := by
  obtain ⟨A, hr, hA, _, hout, hin⟩ := h
  have hc := (isBinaryHierarchy_clusterSet T ρ).2.2.2.1 A (moving_cluster hr hA) B hB
  by_cases hBA : B ⊆ A
  · exact Or.inl (restriction_mono hin (hBA.trans (Finset.subset_insert _ _)))
  rcases hc with hab | hab | hd
  · obtain ⟨b, hb, hbA⟩ := Set.not_subset.mp (show ¬ (B : Set Y) ⊆ A from hBA)
    refine Or.inr ⟨b, hb, restriction_mono hout ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_compl.mpr hbA
    · exact Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp hx (hab h))
  · exact (hBA hab).elim
  · exact Or.inl (restriction_mono hout fun _ hx =>
      Finset.mem_compl.mpr (fun ha => Finset.disjoint_left.mp hd ha hx))

private theorem step_of_iso_target {ρ : Y} {T S U : UnrootedBinaryTree Y} (hs : IsRSPRStep ρ T S)
    (hi : S.Iso U) : IsRSPRStep ρ T U := by
  obtain ⟨A, hr, ht, hS, outside, inside⟩ := hs
  have hcl := clusterSet_eq_of_iso hi ρ
  have hsp : edgeSplits S = edgeSplits U := by
    rw [← splitSet_eq_edgeSplits S ρ, ← splitSet_eq_edgeSplits U ρ]
    simp only [splitSet, hcl]
  have transfer {L : Finset Y} (hL : RootedRestrictionsAgree ρ T S L) :
      RootedRestrictionsAgree ρ T U L := by
    intro a ha b hb c hc hd
    rw [hL a ha b hb c hc hd, rootedTriplet_iff, rootedTriplet_iff]
    simp only [rootedClusterFamily, hcl]
  exact ⟨A, hr, ht, hsp ▸ hS, transfer outside, transfer inside⟩

/-- Let `T` and `U` be rooted binary trees on the same finite label set with auxiliary root leaf
`ρ`, and `B` a cluster of `T`. Suppose their rooted triples differ on `B`, and for every `b ∈ B`
their rooted triples also differ on `Bᶜ ∪ {b}`. Then **every sequence** of rSPR moves taking `T`
to a tree isomorphic to `U` has length at least two.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Lemma 5.5, exclusion of nonpartner edges;
the two-restriction obstruction is derived here. -/
theorem two_le_reachIn_of_restrictions_differ {ρ : Y} {T U : UnrootedBinaryTree Y}
    {B : Finset Y} (hB : B ∈ clusterSet T ρ) (hin : ¬ RootedRestrictionsAgree ρ T U B)
    (hout : ∀ b ∈ B, ¬ RootedRestrictionsAgree ρ T U (insert b Bᶜ)) {k : ℕ}
    (h : RSPRReachIn ρ k T U) : 2 ≤ k := by
  by_contra! hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · obtain ⟨f, rfl, hi, _⟩ := h
    have he := clusterSet_eq_of_iso hi ρ
    apply hin
    intro a _ b _ c _ _
    rw [rootedTriplet_iff, rootedTriplet_iff]
    change TripletIn (rootedClusterFamily ρ (f (Fin.last 0))) a b c ↔ _
    simp only [rootedClusterFamily, he]
  · obtain ⟨f, rfl, hi, hm⟩ := h
    have hstep : IsRSPRStep ρ (f 0) (f (Fin.last 1)) := hm 0
    exact (isRSPRStep_restriction_dichotomy (step_of_iso_target hstep hi) hB).elim hin
      (fun ⟨b, hb, he⟩ => hout b hb he)

/-- For two rooted binary trees on a finite taxon type with auxiliary root leaf `ρ`, suppose a
sequence of rSPR moves joins the trees. If rooted triples disagree within a cluster `B` of the
first tree and also on `Bᶜ ∪ {b}` for every `b ∈ B`, their rSPR distance is at least two.
Reachability supplies a witness for the minimum in the natural-valued distance definition.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, proof of Lemma 5.5; derived here. -/
theorem two_le_rsprDist_of_restrictions_differ {ρ : Y} {T U : UnrootedBinaryTree Y}
    {B : Finset Y} (hB : B ∈ clusterSet T ρ) (hin : ¬ RootedRestrictionsAgree ρ T U B)
    (hout : ∀ b ∈ B, ¬ RootedRestrictionsAgree ρ T U (insert b Bᶜ))
    (hreach : ∃ k, RSPRReachIn ρ k T U) : 2 ≤ rsprDist ρ T U :=
  two_le_reachIn_of_restrictions_differ hB hin hout
    (Nat.sInf_mem (show ({k | RSPRReachIn ρ k T U} : Set ℕ).Nonempty from hreach))

end RootedDistance

end Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork
