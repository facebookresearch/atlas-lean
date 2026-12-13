/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinPruning
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-! # Generalized pruning on a subsplit DAG

A subsplit DAG encodes many rooted binary topologies on a set of taxa at once. Its nodes are
subsplits: pairs $(V, Z)$ of disjoint clades, the left one $V$ holding the least taxon, together
with the leaf subsplits $(\{x\}, \emptyset)$. Weights $P(s \mid t)$ on its edges $t \to s$ (the
conditional probability of the child subsplit $s$ given its parent $t$) give a prior on
topologies, and a transition matrix $M(t \to s)$ on each edge gives every topology a Felsenstein
likelihood. The marginal partial likelihood vector $p(t)$ of a subsplit $t$ sums, over the
topologies $\tau$ below $t$, the Felsenstein partial likelihood vector of $\tau$ times the prior
probability of $\tau$ given $t$.
At a leaf subsplit $t=(\{x\},\emptyset)$, $p(t)$ is the tip vector for $x$.
At a non-leaf subsplit $t$, $p(t)$ is the entrywise product, over its two clades, of the sums of
$M(t \to s)\, p(s)\, P(s \mid t)$ over the DAG edges $t \to s$ out of that clade.

## Main definitions

- `Topology X`: rooted binary topologies with leaves labeled by taxa of `X`.
- `topologies W`: the rooted binary topologies on a finite set `W` of taxa, each once.
- `marginalPartialLik P M obs t`: the marginal partial likelihood vector $p(t)$.

## Main results

- `marginalPartialLik_eq_mul`: the rootward recursion for $p(t)$ (generalized pruning).

## Notes

A subsplit is written as the ordered pair $(V, Z)$ of its left and right clades, with
$\min V < \min Z$: for disjoint clades, the left clade is the lexicographically smaller one exactly
when it holds the smaller least taxon. A rooted binary topology does not order the two subtrees
of a node; `topologies W` keeps the tree whose left subtree holds the least taxon of every
internal node (`mem_topologies`). The weights are indexed as `P s t` for $P(s \mid t)$ and the
matrices as `M t s` for the edge $t \to s$; the Felsenstein vectors come from
`FelsensteinPruning.prune` on `toTree M τ`, which puts $M(t \to s)$ on every edge of $\tau$. The
recursion holds over any commutative semiring, for any weights vanishing off the nodes of the DAG
(normalization and nonnegativity are not needed), any matrices (not only $\exp(\theta Q)$) and any
tip vectors (not only indicators of the observed states).

Not stated here: the source's leafward pass (Lemma 2), the per-edge marginal likelihood
(Lemma 3), the composite likelihood across sites and the optimization of branch lengths.

## References

- S.-H. Jun, H. Nasif, C. Jennings-Shaffer, D. H. Rich, A. Kooperberg, M. Fourment, C. Zhang,
  M. A. Suchard and F. A. Matsen IV, "A topology-marginal composite likelihood via a generalized
  phylogenetic pruning algorithm", Algorithms for Molecular Biology 18 (2023), 10,
  doi:10.1186/s13015-023-00235-1: Sections "Likelihood calculation over a tree using a two-pass
  algorithm" (Eqs. (3) and (5)), "The subsplit directed acyclic graph", "Parameterizing the
  subsplit DAG" (Eqs. (7) and (8)) and "Rootward traversal" (Eq. (9) and Lemma 1, Eq. (10)).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics.SubsplitDAGPruning

open Finset FelsensteinPruning

universe u v w

/-- **Rooted binary topologies.** A rooted binary topology with leaves labeled by taxa of $X$: the
topology `leaf x` of a single taxon $x$, or the topology `node l r` joining the topologies $l$ and
$r$ at a new root.
The two children of a node are ordered, and leaf labels may repeat. For a finite set of taxa,
`topologies` keeps one ordering of each unordered rooted binary tree whose leaves carry those
taxa exactly once.

Source: S.-H. Jun, H. Nasif, C. Jennings-Shaffer, D. H. Rich, A. Kooperberg, M. Fourment,
C. Zhang, M. A. Suchard and F. A. Matsen IV, "A topology-marginal composite likelihood via a
generalized phylogenetic pruning algorithm", Algorithms for Molecular Biology 18 (2023), 10,
Section "Setup for likelihood-based phylogenetics" (topologies as rooted bifurcating trees with
leaves labeled one-to-one by the taxa). -/
inductive Topology (X : Type u) where
  /-- The topology of a single taxon. -/
  | leaf : X → Topology X
  /-- The topology joining two topologies at a new root. -/
  | node : Topology X → Topology X → Topology X
  deriving DecidableEq

namespace Topology

variable {X : Type u} [LinearOrder X]

-- The taxa at the leaves of a topology.
def taxa : Topology X → Finset X
  | leaf x => {x}
  | node l r => taxa l ∪ taxa r

-- The root subsplit of a topology: `({x}, ∅)` for the leaf `x`, and the pair of the taxon sets
-- of the two subtrees for `node l r`.
def rootSplit : Topology X → Finset X × Finset X
  | leaf x => ({x}, ∅)
  | node l r => (taxa l, taxa r)

-- The two clades of the root subsplit of a topology cover its taxa.
theorem rootSplit_fst_union_snd (τ : Topology X) : τ.rootSplit.1 ∪ τ.rootSplit.2 = τ.taxa := by
  cases τ <;> simp [rootSplit, taxa]

-- A topology has a taxon.
theorem taxa_nonempty : ∀ τ : Topology X, τ.taxa.Nonempty
  | leaf x => singleton_nonempty x
  | node l _ => (taxa_nonempty l).mono subset_union_left

-- A topology whose leaves carry distinct taxa and whose every internal node `node l r` has the
-- least of its taxa in `l`.
def IsCanonical : Topology X → Prop
  | leaf _ => True
  | node l r => IsCanonical l ∧ IsCanonical r ∧ Disjoint l.taxa r.taxa ∧ l.taxa.min < r.taxa.min

end Topology

open Topology

variable {X : Type u} [LinearOrder X]

/-- **The rooted binary topologies on a clade.** For a totally ordered set $X$ of taxa and a finite
set $W$ of taxa, `topologies W` is the finite set of the rooted binary topologies on $W$, each
once: the trees whose leaves carry the taxa of $W$, each exactly once, written with the subtree
holding the least taxon of every internal node on the left (`mem_topologies`). For $W = \{x\}$ it
is the single topology `leaf x` (`topologies_singleton`); for $W = \emptyset$ it is empty
(`topologies_empty`). For disjoint clades $A$ and $B$ with $B$ nonempty and $\min A < \min B$,
joining a topology in `topologies A` and one in `topologies B` at a new root gives exactly the
topologies in `topologies (A ∪ B)` whose root subsplit is that pair of clades, $(A, B)$.

Source: S.-H. Jun, H. Nasif, C. Jennings-Shaffer, D. H. Rich, A. Kooperberg, M. Fourment,
C. Zhang, M. A. Suchard and F. A. Matsen IV, "A topology-marginal composite likelihood via a
generalized phylogenetic pruning algorithm", Algorithms for Molecular Biology 18 (2023), 10,
Section "Setup for likelihood-based phylogenetics" (topologies on the taxon set) and Section
"Parameterizing the subsplit DAG" (the one-to-one correspondence between pairs of topologies on
the two clades of a subsplit and topologies on their union); the construction yields only the
topologies whose root subsplit is that pair of clades, the restriction stated here. -/
def topologies (W : Finset X) : Finset (Topology X) :=
  if W.card ≤ 1 then W.image leaf
  else ((W.powerset.filter fun V => V ≠ W ∧ V.min < (W \ V).min).attach).biUnion
    fun V => (topologies V.1 ×ˢ topologies (W \ V.1)).image fun p => node p.1 p.2
termination_by W.card
decreasing_by
  all_goals
    obtain ⟨hVW, hne, hmin⟩ := by simpa only [mem_filter, mem_powerset] using V.2
  · exact card_lt_card (ssubset_of_subset_of_ne hVW hne)
  · refine card_lt_card (sdiff_ssubset hVW ?_)
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, min_empty] at hmin
    exact absurd hmin (not_lt_of_ge le_top)

-- A finite set whose minimum is below another's is nonempty.
private theorem nonempty_of_min_lt {V V' : Finset X} (h : V.min < V'.min) : V.Nonempty := by
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  rw [h0, min_empty] at h
  exact absurd h (not_lt_of_ge le_top)

-- The topologies on `W` are the canonical trees whose taxa are `W`.
theorem mem_topologies {W : Finset X} {τ : Topology X} :
    τ ∈ topologies W ↔ τ.IsCanonical ∧ τ.taxa = W := by
  constructor
  · intro hτ
    induction W using Finset.strongInduction generalizing τ with
    | H W ih =>
      rw [topologies] at hτ
      split_ifs at hτ with h
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hτ
        exact ⟨trivial,
          (eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => card_le_one.1 h y hy x hx⟩).symm⟩
      · obtain ⟨⟨V, hV⟩, -, hτ⟩ := mem_biUnion.1 hτ
        obtain ⟨⟨l, r⟩, hlr, rfl⟩ := mem_image.1 hτ
        obtain ⟨hVW, hne, hmin⟩ := by simpa only [mem_filter, mem_powerset] using hV
        rw [mem_product] at hlr
        obtain ⟨hlc, hl⟩ := ih V (ssubset_of_subset_of_ne hVW hne) hlr.1
        obtain ⟨hrc, hr⟩ := ih (W \ V) (sdiff_ssubset hVW (nonempty_of_min_lt hmin)) hlr.2
        refine ⟨⟨hlc, hrc, ?_, ?_⟩, ?_⟩
        · rw [hl, hr]
          exact disjoint_sdiff
        · rwa [hl, hr]
        · rw [taxa, hl, hr, union_sdiff_of_subset hVW]
  · rintro ⟨hc, rfl⟩
    induction τ with
    | leaf x =>
      rw [topologies, taxa]
      simp
    | node l r ihl ihr =>
      obtain ⟨hlc, hrc, hdisj, hmin⟩ := hc
      have hcard : ¬ (l.taxa ∪ r.taxa).card ≤ 1 := by
        rw [card_union_of_disjoint hdisj]
        have := (taxa_nonempty l).card_pos
        have := (taxa_nonempty r).card_pos
        omega
      have hne : l.taxa ≠ l.taxa ∪ r.taxa := by
        intro h
        obtain ⟨b, hb⟩ := taxa_nonempty r
        exact disjoint_left.1 hdisj (h ▸ mem_union_right _ hb) hb
      rw [taxa, topologies]
      simp only [hcard, ↓reduceIte]
      refine mem_biUnion.2 ⟨⟨l.taxa, ?_⟩, mem_attach _ _, ?_⟩
      · rw [mem_filter, mem_powerset, union_sdiff_cancel_left hdisj]
        exact ⟨subset_union_left, hne, hmin⟩
      · change node l r ∈ (topologies l.taxa ×ˢ topologies ((l.taxa ∪ r.taxa) \ l.taxa)).image _
        rw [union_sdiff_cancel_left hdisj]
        exact mem_image.2 ⟨(l, r), mem_product.2 ⟨ihl hlc, ihr hrc⟩, rfl⟩

-- A topology on `W` has the taxa `W`.
theorem taxa_eq_of_mem_topologies {W : Finset X} {τ : Topology X} (hτ : τ ∈ topologies W) :
    τ.taxa = W :=
  (mem_topologies.1 hτ).2

-- The only topology on a single taxon is its leaf.
theorem topologies_singleton (x : X) : topologies ({x} : Finset X) = {leaf x} := by
  rw [topologies]
  simp

-- There is no topology on the empty set of taxa.
theorem topologies_empty : topologies (∅ : Finset X) = ∅ := by
  rw [topologies]
  simp

-- The topologies on `A ∪ B` with root subsplit `(A, B)` are the joins of a topology on `A` and a
-- topology on `B`.
private theorem filter_topologies_rootSplit {A B : Finset X} (hAB : Disjoint A B) (hB : B.Nonempty)
    (hmin : A.min < B.min) :
    (topologies (A ∪ B)).filter (fun τ => τ.rootSplit = (A, B)) =
      (topologies A ×ˢ topologies B).image fun p => node p.1 p.2 := by
  have hA : A.Nonempty := nonempty_of_min_lt hmin
  have hcard : ¬ (A ∪ B).card ≤ 1 := by
    rw [card_union_of_disjoint hAB]
    have := hA.card_pos
    have := hB.card_pos
    omega
  have hAW : A ≠ A ∪ B := by
    intro h
    obtain ⟨b, hb⟩ := hB
    have hbA : b ∈ A := h ▸ mem_union_right A hb
    exact disjoint_left.1 hAB hbA hb
  ext τ
  rw [mem_filter, topologies]
  simp only [hcard, ↓reduceIte]
  rw [mem_biUnion]
  constructor
  · rintro ⟨⟨⟨V, hV⟩, -, hτ⟩, hroot⟩
    obtain ⟨⟨l, r⟩, hlr, rfl⟩ := mem_image.1 hτ
    rw [mem_product] at hlr
    have hl := taxa_eq_of_mem_topologies hlr.1
    have hr := taxa_eq_of_mem_topologies hlr.2
    simp only [rootSplit, hl, hr, Prod.mk.injEq] at hroot
    obtain ⟨rfl, h2⟩ := hroot
    exact mem_image.2 ⟨(l, r), mem_product.2 ⟨hlr.1, h2 ▸ hlr.2⟩, rfl⟩
  · intro hτ
    obtain ⟨⟨l, r⟩, hlr, rfl⟩ := mem_image.1 hτ
    rw [mem_product] at hlr
    refine ⟨⟨⟨A, ?_⟩, mem_attach _ _, ?_⟩, ?_⟩
    · rw [mem_filter, mem_powerset, union_sdiff_cancel_left hAB]
      exact ⟨subset_union_left, hAW, hmin⟩
    · change node l r ∈ (topologies A ×ˢ topologies ((A ∪ B) \ A)).image _
      rw [union_sdiff_cancel_left hAB]
      exact mem_image.2 ⟨(l, r), mem_product.2 hlr, rfl⟩
    · simp only [rootSplit, taxa_eq_of_mem_topologies hlr.1, taxa_eq_of_mem_topologies hlr.2]

variable {S : Type v} [Fintype S] {R : Type w} [CommSemiring R]

-- The prior probability `P(τ | t)` of a topology given its root subsplit `t` (Eq. (8)): the
-- product over its edges `t → s` of `P s t`.
def topologyProb (P : Finset X × Finset X → Finset X × Finset X → R) : Topology X → R
  | leaf _ => 1
  | node l r => P l.rootSplit (l.taxa, r.taxa) * topologyProb P l *
      (P r.rootSplit (l.taxa, r.taxa) * topologyProb P r)

-- The pruning tree of a topology, with the transition matrix `M t s` on each edge `t → s`.
def toTree (M : Finset X × Finset X → Finset X × Finset X → S → S → R) :
    Topology X → Tree X S R
  | leaf x => .leaf x
  | node l r => .node (M (l.taxa, r.taxa) l.rootSplit) (toTree M l)
      (M (l.taxa, r.taxa) r.rootSplit) (toTree M r)

/-- **Marginal partial likelihood vector of a subsplit.** Let $X$ be a totally ordered set of taxa,
$S$ a finite set of states and $R$ a commutative semiring. A subsplit is a pair $t = (V, Z)$ of
finite sets of taxa, its left and right clades. Let $P(s \mid t) \in R$ be weights indexed by pairs
of subsplits (the conditional probability of a child subsplit $s$ given its parent $t$),
$M(t \to s)$ an $S \times S$ matrix over $R$ for each pair (the transition matrix on the edge
$t \to s$), and $\mathrm{obs}_x \in R^S$ a tip vector for each taxon $x$. For a canonical rooted
binary topology in the sum below $\tau$, its root subsplit is the pair of the taxon sets of its two
subtrees, the left one holding the least taxon, and $(\{x\}, \emptyset)$ for the leaf $x$; let
$P(\tau \mid t)$ be the product of $P(s' \mid t')$ over the edges of $\tau$, from the root subsplit
$t'$ of a subtree to the root subsplit $s'$ of one of its two subtrees, and let $p(\tau) \in R^S$ be
the Felsenstein partial likelihood vector at the root of $\tau$, with the matrix $M(t' \to s')$ on
each such edge and the tip vector $\mathrm{obs}_x$ at the leaf $x$. Then
`marginalPartialLik P M obs t` is $p(t) = \sum_\tau p(\tau)\, P(\tau \mid t)$, the sum over the
rooted binary topologies $\tau$ on $V \cup Z$ with root subsplit $t$. For the leaf subsplit
$(\{x\}, \emptyset)$ the sum has the single term of the leaf $x$, and
$p((\{x\}, \emptyset)) = \mathrm{obs}_x$ (`marginalPartialLik_leaf`).

Source: S.-H. Jun, H. Nasif, C. Jennings-Shaffer, D. H. Rich, A. Kooperberg, M. Fourment,
C. Zhang, M. A. Suchard and F. A. Matsen IV, "A topology-marginal composite likelihood via a
generalized phylogenetic pruning algorithm", Algorithms for Molecular Biology 18 (2023), 10,
Section "Rootward traversal", Eq. (9), with $P(\tau \mid t)$ as in Eq. (8) and $p(\tau)$ as in
Eqs. (3) and (5), defined there for a non-leaf subsplit of a subsplit DAG, with conditional
probabilities on its edges, transition matrices $P(\theta(t \to s))$ and, at a leaf subsplit, the
tip partial likelihood vector of the observed base. Arbitrary weights, matrices and tip vectors
over a commutative semiring are introduced here. -/
def marginalPartialLik (P : Finset X × Finset X → Finset X × Finset X → R)
    (M : Finset X × Finset X → Finset X × Finset X → S → S → R) (obs : X → S → R)
    (t : Finset X × Finset X) (a : S) : R :=
  ∑ τ ∈ topologies (t.1 ∪ t.2) with τ.rootSplit = t, prune obs (toTree M τ) a * topologyProb P τ

-- Summing over the topologies of a clade groups them by their root subsplit.
private theorem sum_topologies_eq_sum_nodes (D : Finset (Finset X × Finset X))
    (P : Finset X × Finset X → Finset X × Finset X → R)
    (M : Finset X × Finset X → Finset X × Finset X → S → S → R) (obs : X → S → R)
    (t : Finset X × Finset X) (hP : ∀ s ∉ D, P s t = 0) (C : Finset X) (a : S) :
    ∑ τ ∈ topologies C, (∑ b, M t τ.rootSplit a b * prune obs (toTree M τ) b) *
        P τ.rootSplit t * topologyProb P τ =
      ∑ s ∈ D with s.1 ∪ s.2 = C,
        (∑ b, M t s a b * marginalPartialLik P M obs s b) * P s t := by
  set f : Topology X → R := fun τ => (∑ b, M t τ.rootSplit a b * prune obs (toTree M τ) b) *
    P τ.rootSplit t * topologyProb P τ with hf
  have h1 : ∀ s ∈ D.filter (fun s => s.1 ∪ s.2 = C),
      (∑ b, M t s a b * marginalPartialLik P M obs s b) * P s t =
        ∑ τ ∈ topologies C, if τ.rootSplit = s then f τ else 0 := by
    intro s hs
    have hsC : s.1 ∪ s.2 = C := (mem_filter.1 hs).2
    rw [← sum_filter]
    simp only [marginalPartialLik, hsC, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun τ hτ => ?_
    rw [hf]
    dsimp only
    rw [(mem_filter.1 hτ).2]
    simp only [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun τ hτ => ?_
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · have hτD : τ.rootSplit ∉ D := by
      intro hD
      apply h
      rw [mem_filter, rootSplit_fst_union_snd, taxa_eq_of_mem_topologies hτ]
      exact ⟨hD, rfl⟩
    rw [hf]
    simp only [hP _ hτD, mul_zero, zero_mul]

-- At a leaf subsplit `({x}, ∅)` the marginal partial likelihood vector is the tip vector `obs x`.
theorem marginalPartialLik_leaf (P : Finset X × Finset X → Finset X × Finset X → R)
    (M : Finset X × Finset X → Finset X × Finset X → S → S → R) (obs : X → S → R) (x : X) (a : S) :
    marginalPartialLik P M obs ({x}, ∅) a = obs x a := by
  have hr : (leaf x).rootSplit = ({x}, ∅) := rfl
  rw [marginalPartialLik, union_empty, topologies_singleton, filter_singleton]
  simp only [hr, ↓reduceIte, sum_singleton]
  simp [toTree, topologyProb, prune]

/-- **Generalized pruning: the rootward recursion on a subsplit DAG.** Let $X$ be a totally ordered
set of taxa, $S$ a finite set of states and $R$ a commutative semiring, with subsplits, weights
$P(s \mid t)$, matrices $M(t \to s)$, tip vectors $\mathrm{obs}_x$ and marginal partial likelihood
vectors $p(t) \in R^S$ as in `marginalPartialLik`: $p(t)$ is the sum of $p(\tau)\, P(\tau \mid t)$
over the rooted binary topologies $\tau$ with root subsplit $t$, where $P(\tau \mid t)$ is the
product of $P(s' \mid t')$ over the edges $t' \to s'$ of $\tau$ and $p(\tau)$ is the Felsenstein
partial likelihood vector of $\tau$ with the matrix $M(t' \to s')$ on each edge and
$\mathrm{obs}_x$ at the leaf $x$. Let $D$ be a finite set of subsplits (the nodes of a subsplit
DAG). Let $t = (A, B)$ be a subsplit with two nonempty clades and left clade $A$: $A$ and $B$ are
disjoint finite sets of taxa with $B$ nonempty and $\min A < \min B$. Suppose that
$P(s \mid t) = 0$ for every subsplit $s$ that is not a node of $D$. Then for every state $a$,
$p(t)_a = L_a R_a$, where $L_a = \sum_s \big(M(t \to s)\, p(s)\big)_a\, P(s \mid t)$ over the
nodes $s = (V, Z)$ of $D$ with $V \cup Z = A$,
$R_a = \sum_{s'} \big(M(t \to s')\, p(s')\big)_a\, P(s' \mid t)$ over the nodes $s' = (V, Z)$ of
$D$ with $V \cup Z = B$, and $(M v)_a = \sum_b M_{a b}\, v_b$. When $t$ is a node of $D$, the two
sums run over the DAG edges out of the left and the right clade of $t$.

Source: S.-H. Jun, H. Nasif, C. Jennings-Shaffer, D. H. Rich, A. Kooperberg, M. Fourment,
C. Zhang, M. A. Suchard and F. A. Matsen IV, "A topology-marginal composite likelihood via a
generalized phylogenetic pruning algorithm", Algorithms for Molecular Biology 18 (2023), 10,
Section "Rootward traversal", Lemma 1, Eq. (10), with $p(t)$ as in Eq. (9), stated there for a
subsplit of a subsplit DAG built from a collection of topologies, with conditional probabilities
forming a distribution over the child subsplits of each subsplit-clade, transition matrices
$P(\theta(t \to s))$ and the tip partial likelihood vectors of the observed bases. Arbitrary node
sets, weights vanishing off the nodes, matrices and tip vectors over a commutative semiring are
derived here. -/
theorem marginalPartialLik_eq_mul (D : Finset (Finset X × Finset X))
    (P : Finset X × Finset X → Finset X × Finset X → R)
    (M : Finset X × Finset X → Finset X × Finset X → S → S → R) (obs : X → S → R)
    {A B : Finset X} (hAB : Disjoint A B) (hB : B.Nonempty) (hmin : A.min < B.min)
    (hP : ∀ s ∉ D, P s (A, B) = 0) (a : S) :
    marginalPartialLik P M obs (A, B) a =
      (∑ s ∈ D with s.1 ∪ s.2 = A,
          (∑ b, M (A, B) s a b * marginalPartialLik P M obs s b) * P s (A, B)) *
        ∑ s ∈ D with s.1 ∪ s.2 = B,
          (∑ b, M (A, B) s a b * marginalPartialLik P M obs s b) * P s (A, B) := by
  rw [← sum_topologies_eq_sum_nodes D P M obs (A, B) hP A a,
    ← sum_topologies_eq_sum_nodes D P M obs (A, B) hP B a, sum_mul_sum, marginalPartialLik]
  simp only
  rw [filter_topologies_rootSplit hAB hB hmin, sum_image (fun p _ q _ h => by
    cases p; cases q; simp only [node.injEq] at h; rw [h.1, h.2]), sum_product]
  refine sum_congr rfl fun τ₁ h₁ => sum_congr rfl fun τ₂ h₂ => ?_
  simp only [toTree, topologyProb, prune, taxa_eq_of_mem_topologies h₁,
    taxa_eq_of_mem_topologies h₂]
  ring

end Cslib.Bioinformatics.Phylogenetics.SubsplitDAGPruning
