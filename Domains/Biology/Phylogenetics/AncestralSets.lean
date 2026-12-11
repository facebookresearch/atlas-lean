/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! # Ancestral sets of phylogenetic networks

A phylogenetic network on a finite set $X$ is an acyclic digraph with a root of in-degree $0$ and
out-degree $2$, leaves of in-degree $1$ and out-degree $0$ forming the set $X$, and other vertices
that are tree vertices (in-degree $1$, out-degree $2$) or reticulations (in-degree at least $2$,
out-degree $1$). The ancestral set $\gamma(x)$ of a leaf $x$ collects the non-leaf vertices from
which $x$ is reachable. The ancestral sets recognize the cherries of the network and, under a
condition on the parents of the reticulation, its reticulated cherries.

## Main definitions

- `IsNetwork`: a phylogenetic network on $X$ with root $\rho$; `IsBinary`: one whose
  reticulations have in-degree $2$.
- `IsTreeVertex`, `IsReticulation`: vertices of in-degree $1$ and out-degree $2$, and of
  in-degree at least $2$ and out-degree $1$.
- `ancestralSet`: the ancestral set $\gamma(x)$.
- `IsCherry`, `IsReticulatedCherry`: two leaves with a common parent, and two leaves $a$, $b$ such
  that the parent of $b$ is a reticulation and a child of the parent of $a$.

## Main results

- `ancestralSet_subset_iff`: for a leaf $a$ with parent $p_a$ and any vertex $b$,
  $\gamma(a) \subseteq \gamma(b)$ exactly when $b$ is reachable from $p_a$.
- `isCherry_iff`: two distinct leaves form a cherry exactly when their ancestral sets are equal.
- `isReticulatedCherry_iff`: two distinct leaves $a$, $b$ form a reticulated cherry with
  reticulation leaf $b$ whose grandparents are all tree vertices or the root exactly when
  $\gamma(a) \subsetneq \gamma(b)$, no leaf $x \ne b$ has $\gamma(a) \subsetneq \gamma(x)$, and
  exactly one vertex lies in $\gamma(b)$ but in no $\gamma(x)$ with $x \ne b$ a leaf.
- `figTwo_isReticulatedCherry`: a binary network with a stack in which a reticulated cherry
  fails the last of these conditions.

## Implementation notes

The network is a `Digraph` on a finite vertex type, so it has no parallel arcs; reachability is
`Relation.ReflTransGen` of adjacency, so every vertex is reachable from itself. The results need
no binarity. Not stated here: that the network of `figTwo` is an orchard network.

## References

- P. L. Erdős, C. Semple and M. Steel, "A class of phylogenetic networks reconstructable from
  ancestral profiles", arXiv:1901.04064v2 (2019): Section 2 and Section 3, Lemma 3.1 and
  Corollary 3.2. Published in Mathematical Biosciences 313 (2019), 33–40 (not read).
- A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
  profiles", arXiv:2012.00109v1 (2020): Section 2, Fig. 2, and the Appendix, Lemma 5.1. Published
  in Mathematical Biosciences 332 (2021), 108537 (not read).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.AncestralSets

open Relation

variable {V : Type*} [Fintype V]

section Defs

variable (G : Digraph V) [DecidableRel G.Adj]

-- The children of `v`: the vertices `w` with an arc `v → w`.
@[nolint docBlame]
def children (v : V) : Finset V :=
  {w | G.Adj v w}

/-- **Tree vertex.** A vertex $v$ of a digraph is a tree vertex when it has in-degree $1$ and
out-degree $2$.

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Section 2, stated there for the vertices of a phylogenetic
network. -/
def IsTreeVertex (v : V) : Prop :=
  (G.parentsOf v).card = 1 ∧ (children G v).card = 2

/-- **Reticulation.** A vertex $v$ of a digraph is a reticulation when it has in-degree at least
$2$ and out-degree $1$.

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Section 2, stated there for the vertices of a phylogenetic
network. -/
def IsReticulation (v : V) : Prop :=
  2 ≤ (G.parentsOf v).card ∧ (children G v).card = 1

instance (v : V) : Decidable (IsTreeVertex G v) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (v : V) : Decidable (IsReticulation G v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Phylogenetic network.** A digraph $G$ on a finite vertex set $V$, with a vertex $\rho$ and a
set $X \subseteq V$, is a phylogenetic network on $X$ with root $\rho$ when:
- $G$ is acyclic (no vertex reaches itself by a directed path of positive length);
- $\rho$ has in-degree $0$ and out-degree $2$;
- $X$ is the set of vertices of out-degree $0$ (the leaves), and every leaf has in-degree $1$;
- every other vertex is a tree vertex (in-degree $1$, out-degree $2$) or a reticulation
  (in-degree at least $2$, out-degree $1$).

A digraph has no parallel arcs.

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Section 2, stated there for a nonempty finite set $X$; the
single vertex that the source also admits as a network on one leaf is not covered here. -/
structure IsNetwork (ρ : V) (X : Finset V) : Prop where
  /-- The digraph is acyclic. -/
  isAcyclic : G.IsAcyclic
  /-- The root has in-degree $0$. -/
  parentsOf_root : G.parentsOf ρ = ∅
  /-- The root has out-degree $2$. -/
  card_children_root : (children G ρ).card = 2
  /-- The leaves are the vertices of out-degree $0$. -/
  mem_iff : ∀ v, v ∈ X ↔ children G v = ∅
  /-- Every leaf has in-degree $1$. -/
  card_parentsOf_of_mem : ∀ x ∈ X, (G.parentsOf x).card = 1
  /-- Every other vertex is a tree vertex or a reticulation. -/
  isTreeVertex_or_isReticulation :
    ∀ v, v ≠ ρ → v ∉ X → IsTreeVertex G v ∨ IsReticulation G v

/-- **Binary phylogenetic network.** A phylogenetic network on $X$ with root $\rho$ is binary when
every reticulation has in-degree exactly $2$.

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Section 2, which asks every vertex of the network to have
in-degree at most $2$, stated there for phylogenetic networks. -/
def IsBinary (ρ : V) (X : Finset V) : Prop :=
  IsNetwork G ρ X ∧ ∀ v, IsReticulation G v → (G.parentsOf v).card = 2

/-- **Ancestral set.** For a digraph $G$ on $V$, a set $X \subseteq V$ and a vertex $x$, the
ancestral set $\gamma(x)$ is the set of vertices $v \notin X$ from which $x$ is reachable by a
directed path, the path of length $0$ included. In a phylogenetic network on $X$ and for a leaf
$x$, it is the set of non-leaf vertices from which $x$ is reachable.

Source: P. L. Erdős, C. Semple and M. Steel, "A class of phylogenetic networks reconstructable from
ancestral profiles", arXiv:1901.04064v2 (2019), Section 2, stated there for a leaf $x$ of a binary
phylogenetic network. -/
def ancestralSet (X : Finset V) (x : V) : Set V :=
  {v | v ∉ X ∧ ReflTransGen G.Adj v x}

/-- **Cherry of a phylogenetic network.** Two vertices $a$, $b$ form a cherry of a digraph $G$
with leaf set $X$, in practice a phylogenetic network on $X$, when they are distinct elements of
$X$ with a common parent. In a phylogenetic network, where every leaf
has a single parent, this says that the parents $p_a$ of $a$ and $p_b$ of $b$ are equal.

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Section 2, stated there for $2$-element subsets of the leaf
set of a phylogenetic network. -/
def IsCherry (X : Finset V) (a b : V) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∃ p, G.Adj p a ∧ G.Adj p b

/-- **Reticulated cherry of a phylogenetic network.** Two vertices $a$, $b$ form a reticulated
cherry of a digraph $G$ with leaf set $X$, in practice a phylogenetic network on $X$, with
reticulation leaf $b$, when they are distinct elements of $X$ and there are vertices $p_a$, $p_b$
with arcs $p_a \to a$, $p_b \to b$ and $p_a \to p_b$, where $p_b$ is a reticulation. In a
phylogenetic network, where every leaf has a single parent, $p_a$ and $p_b$ are the parents of
$a$ and $b$.

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Section 2, stated there for $2$-element subsets of the leaf
set of a phylogenetic network. -/
def IsReticulatedCherry (X : Finset V) (a b : V) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧
    ∃ pa pb, G.Adj pa a ∧ G.Adj pb b ∧ IsReticulation G pb ∧ G.Adj pa pb

end Defs

section Network

variable {G : Digraph V} [DecidableRel G.Adj] {ρ : V} {X : Finset V}

theorem mem_children {v w : V} : w ∈ children G v ↔ G.Adj v w := by
  simp [children]

namespace IsNetwork

variable (hN : IsNetwork G ρ X)
include hN

private theorem not_mem_of_adj {v w : V} (h : G.Adj v w) : v ∉ X := by
  intro hv
  have := (hN.mem_iff v).1 hv
  have hw : w ∈ children G v := mem_children.2 h
  simp [this] at hw

private theorem not_adj_of_mem {x w : V} (hx : x ∈ X) : ¬ G.Adj x w :=
  fun h => hN.not_mem_of_adj h hx

private theorem exists_child_of_not_mem {v : V} (hv : v ∉ X) : ∃ w, G.Adj v w := by
  have hne : children G v ≠ ∅ := fun h => hv ((hN.mem_iff v).2 h)
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hne
  exact ⟨w, mem_children.1 hw⟩

private theorem exists_parent {x : V} (hx : x ∈ X) : ∃ p, G.Adj p x := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (hN.card_parentsOf_of_mem x hx)
  exact ⟨p, Digraph.mem_parentsOf.1 (hp ▸ Finset.mem_singleton_self p)⟩

private theorem parent_unique {x p q : V} (hx : x ∈ X) (hp : G.Adj p x) (hq : G.Adj q x) :
    p = q := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (hN.card_parentsOf_of_mem x hx)
  have hp' : p ∈ G.parentsOf x := Digraph.mem_parentsOf.2 hp
  have hq' : q ∈ G.parentsOf x := Digraph.mem_parentsOf.2 hq
  rw [hr, Finset.mem_singleton] at hp' hq'
  rw [hp', hq']

-- A leaf reaches nothing but itself.
private theorem eq_of_reflTransGen_of_mem {x y : V} (hx : x ∈ X) (h : ReflTransGen G.Adj x y) :
    y = x := by
  rcases h.cases_head with h | ⟨c, hc, -⟩
  · exact h.symm
  · exact absurd hc (hN.not_adj_of_mem hx)

-- A path from a non-leaf to a leaf goes through the leaf's parent.
private theorem reflTransGen_parent {v x p : V} (hx : x ∈ X) (hp : G.Adj p x) (hv : v ∉ X)
    (h : ReflTransGen G.Adj v x) : ReflTransGen G.Adj v p := by
  rcases h.cases_tail with h | ⟨c, hvc, hcx⟩
  · exact absurd (h ▸ hx) hv
  · rwa [hN.parent_unique hx hp hcx]

private theorem eq_of_reflTransGen_of_reflTransGen {u v : V} (huv : ReflTransGen G.Adj u v)
    (hvu : ReflTransGen G.Adj v u) : u = v := by
  rcases reflTransGen_iff_eq_or_transGen.1 huv with h | h
  · exact h.symm
  · exact absurd (h.trans_left hvu) (hN.isAcyclic u)

private theorem wellFounded_swap : WellFounded (Function.swap G.Adj) := by
  have hrev : (⟨Function.swap G.Adj⟩ : Digraph V).IsAcyclic :=
    fun v hv => hN.isAcyclic v (transGen_swap.1 hv)
  exact Digraph.isAcyclic_iff_wellFounded.1 hrev

-- Every vertex reaches a leaf.
private theorem exists_mem_reflTransGen (v : V) : ∃ x ∈ X, ReflTransGen G.Adj v x := by
  induction v using hN.wellFounded_swap.induction with
  | _ v ih =>
    by_cases hv : v ∈ X
    · exact ⟨v, hv, ReflTransGen.refl⟩
    · obtain ⟨w, hw⟩ := hN.exists_child_of_not_mem hv
      obtain ⟨x, hx, hwx⟩ := ih w hw
      exact ⟨x, hx, ReflTransGen.head hw hwx⟩

private theorem ne_root_of_card_children_ne_two {v : V} (h : (children G v).card ≠ 2) : v ≠ ρ :=
  fun hv => h (hv ▸ hN.card_children_root)

private theorem isReticulation_of_card_children_eq_one {v : V} (hv : v ∉ X)
    (h : (children G v).card = 1) : IsReticulation G v := by
  have hρ : v ≠ ρ := hN.ne_root_of_card_children_ne_two (by omega)
  rcases hN.isTreeVertex_or_isReticulation v hρ hv with ht | hr
  · exact absurd ht.2 (by omega)
  · exact hr

private theorem card_children_le_two (v : V) : (children G v).card ≤ 2 := by
  by_cases hv : v ∈ X
  · rw [(hN.mem_iff v).1 hv]
    simp
  · by_cases hρ : v = ρ
    · rw [hρ, hN.card_children_root]
    · rcases hN.isTreeVertex_or_isReticulation v hρ hv with h | h
      · rw [h.2]
      · rw [h.2]
        omega

end IsNetwork

private theorem eq_of_card_children_eq_one {v c w : V} (h : (children G v).card = 1)
    (hc : G.Adj v c) (hw : G.Adj v w) : w = c := by
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 h
  have hc' : c ∈ children G v := mem_children.2 hc
  have hw' : w ∈ children G v := mem_children.2 hw
  rw [hd, Finset.mem_singleton] at hc' hw'
  rw [hc', hw']

private theorem card_children_eq_one {v c : V} (hc : G.Adj v c) (h : ∀ w, G.Adj v w → w = c) :
    (children G v).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨c, Finset.ext fun w => by
    rw [mem_children, Finset.mem_singleton]
    exact ⟨h w, fun hw => hw ▸ hc⟩⟩

variable (G)

/-- **Ancestral sets and reachability.** Let $G$ be a phylogenetic network on $X$ with root
$\rho$, let $a \in X$ be a leaf with parent $p_a$, and let $b$ be any vertex. For a vertex $y$, let
$\gamma(y)$ be the ancestral set of $y$: the set of vertices outside $X$ from which $y$ is reachable
by a directed path, possibly of length $0$. Then $\gamma(a) \subseteq \gamma(b)$ if and only if $b$
is reachable from $p_a$.

Source: P. L. Erdős, C. Semple and M. Steel, "A class of phylogenetic networks reconstructable from
ancestral profiles", arXiv:1901.04064v2 (2019), Section 3, Lemma 3.1, stated there for binary
networks and two distinct leaves, with the parent of $b$ reachable from $p_a$. The statement for
every network and every vertex $b$ is derived here. -/
theorem ancestralSet_subset_iff (hN : IsNetwork G ρ X) {a b pa : V} (ha : a ∈ X)
    (hpa : G.Adj pa a) :
    ancestralSet G X a ⊆ ancestralSet G X b ↔ ReflTransGen G.Adj pa b := by
  constructor
  · intro h
    exact (h ⟨hN.not_mem_of_adj hpa, ReflTransGen.single hpa⟩).2
  · rintro hb v ⟨hv, hva⟩
    exact ⟨hv, (hN.reflTransGen_parent ha hpa hv hva).trans hb⟩

/-- **Ancestral sets detect cherries.** Let $G$ be a phylogenetic network on $X$ with root $\rho$,
and let $a \ne b$ be leaves, with ancestral sets $\gamma(a)$ and $\gamma(b)$ (the sets of vertices
outside $X$ from which $a$, respectively $b$, is reachable). Then $\{a, b\}$ is a cherry (the parent
$p_a$ of $a$ equals the parent $p_b$ of $b$) if and only if $\gamma(a) = \gamma(b)$.

Source: P. L. Erdős, C. Semple and M. Steel, "A class of phylogenetic networks reconstructable from
ancestral profiles", arXiv:1901.04064v2 (2019), Section 3, Corollary 3.2, stated there for binary
networks. The statement for every network is derived here. -/
theorem isCherry_iff (hN : IsNetwork G ρ X) {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    IsCherry G X a b ↔ ancestralSet G X a = ancestralSet G X b := by
  obtain ⟨pa, hpa⟩ := hN.exists_parent ha
  obtain ⟨pb, hpb⟩ := hN.exists_parent hb
  constructor
  · rintro ⟨-, -, -, p, hpa', hpb'⟩
    refine Set.Subset.antisymm ?_ ?_
    · exact (ancestralSet_subset_iff G hN ha hpa').2 (ReflTransGen.single hpb')
    · exact (ancestralSet_subset_iff G hN hb hpb').2 (ReflTransGen.single hpa')
  · intro h
    have h1 := (ancestralSet_subset_iff G hN ha hpa).1 h.le
    have h2 := (ancestralSet_subset_iff G hN hb hpb).1 h.ge
    have h1' := hN.reflTransGen_parent hb hpb (hN.not_mem_of_adj hpa) h1
    have h2' := hN.reflTransGen_parent ha hpa (hN.not_mem_of_adj hpb) h2
    have hp : pa = pb := hN.eq_of_reflTransGen_of_reflTransGen h1' h2'
    exact ⟨ha, hb, hab, pa, hpa, hp ▸ hpb⟩

/-- **Ancestral sets detect reticulated cherries.** Let $G$ be a phylogenetic network on $X$ with
root $\rho$, and let $a \ne b$ be leaves, with parents $p_a$ and $p_b$. For a leaf $y$, let
$\gamma(y)$ be its ancestral set: the set of vertices outside $X$ from which $y$ is reachable. Then
the following are equivalent:
- $\{a, b\}$ is a reticulated cherry with reticulation leaf $b$ ($p_b$ is a reticulation and
  $p_a \to p_b$ is an arc), and every grandparent of $b$ (every parent of $p_b$) is a tree vertex
  or the root;
- (i) $\gamma(a) \subsetneq \gamma(b)$, (ii) there is no leaf $x \ne b$ with
  $\gamma(a) \subsetneq \gamma(x)$, and (iii) exactly one vertex lies in $\gamma(b)$ but in no
  $\gamma(x)$ with $x \ne b$ a leaf.

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Appendix, Lemma 5.1, which requires every grandparent of $b$
to be a tree vertex, stated there for phylogenetic networks whose reticulations have in-degree at
least $2$. The condition that allows the root as a grandparent, and the proof, are derived here. -/
theorem isReticulatedCherry_iff (hN : IsNetwork G ρ X) {a b : V} (ha : a ∈ X) (hb : b ∈ X)
    (hab : a ≠ b) :
    (IsReticulatedCherry G X a b ∧ ∀ p g, G.Adj p b → G.Adj g p → g = ρ ∨ IsTreeVertex G g) ↔
      (ancestralSet G X a ⊂ ancestralSet G X b ∧
        (¬ ∃ x ∈ X, x ≠ b ∧ ancestralSet G X a ⊂ ancestralSet G X x) ∧
        ∃! v, v ∈ ancestralSet G X b ∧ ∀ x ∈ X, x ≠ b → v ∉ ancestralSet G X x) := by
  classical
  constructor
  · rintro ⟨⟨-, -, -, pa, pb, hpa, hpb, hret, hpapb⟩, hgp⟩
    have hpaX : pa ∉ X := hN.not_mem_of_adj hpa
    have hpbX : pb ∉ X := hN.not_mem_of_adj hpb
    -- The only leaf below `pb` is `b`.
    have hpb_only : ∀ x ∈ X, ReflTransGen G.Adj pb x → x = b := by
      intro x hx h
      rcases h.cases_head with h | ⟨c, hc, hcx⟩
      · exact absurd (h ▸ hx) hpbX
      · rw [eq_of_card_children_eq_one hret.2 hpb hc] at hcx
        exact hN.eq_of_reflTransGen_of_mem hb hcx
    refine ⟨?_, ?_, ?_⟩
    · refine ssubset_iff_subset_not_subset.2
        ⟨(ancestralSet_subset_iff G hN ha hpa).2 (ReflTransGen.head hpapb (.single hpb)), ?_⟩
      intro hsub
      exact hab (hpb_only a ha (hsub ⟨hpbX, .single hpb⟩).2)
    · rintro ⟨x, hx, hxb, hsub⟩
      have hpax := (ancestralSet_subset_iff G hN ha hpa).1 hsub.subset
      -- The children of `pa` are `a` and `pb`.
      have hne : a ≠ pb := fun h => hpbX (h ▸ ha)
      have hsub2 : ({a, pb} : Finset V) ⊆ children G pa := by
        intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_children.2 hpa
        · exact mem_children.2 hpapb
      have heq : ({a, pb} : Finset V) = children G pa :=
        Finset.eq_of_subset_of_card_le hsub2
          (by rw [Finset.card_pair hne]; exact hN.card_children_le_two pa)
      rcases hpax.cases_head with h | ⟨c, hc, hcx⟩
      · exact hpaX (h ▸ hx)
      · have hc' : c ∈ ({a, pb} : Finset V) := heq ▸ mem_children.2 hc
        rw [Finset.mem_insert, Finset.mem_singleton] at hc'
        rcases hc' with rfl | rfl
        · rw [hN.eq_of_reflTransGen_of_mem ha hcx] at hsub
          exact hsub.ne rfl
        · exact hxb (hpb_only x hx hcx)
    · refine ⟨pb, ⟨⟨hpbX, .single hpb⟩, fun x hx hxb hγ => hxb (hpb_only x hx hγ.2)⟩, ?_⟩
      rintro v ⟨⟨hvX, hvb⟩, hvonly⟩
      -- Every vertex that reaches `b` and no other leaf is `pb`.
      have key : ∀ v, v ∉ X → ReflTransGen G.Adj v b →
          (∀ x ∈ X, x ≠ b → ¬ ReflTransGen G.Adj v x) → v = pb := by
        intro v
        induction v using hN.wellFounded_swap.induction with
        | _ v ih =>
          intro hvX hvb hvonly
          by_contra hvpb
          have hch : ∀ c, G.Adj v c → c = pb := by
            intro c hc
            have hcX : c ∉ X := by
              intro hcX
              by_cases hcb : c = b
              · rw [hcb] at hc
                exact hvpb (hN.parent_unique hb hc hpb)
              · exact hvonly c hcX hcb (.single hc)
            obtain ⟨x, hx, hcx⟩ := hN.exists_mem_reflTransGen c
            have hxb : x = b := by
              by_contra hxb
              exact hvonly x hx hxb (ReflTransGen.head hc hcx)
            rw [hxb] at hcx
            exact ih c hc hcX hcx fun y hy hyb hcy => hvonly y hy hyb (ReflTransGen.head hc hcy)
          obtain ⟨c, hc⟩ := hN.exists_child_of_not_mem hvX
          have hcpb := hch c hc
          have hcard : (children G v).card = 1 := card_children_eq_one hc fun w hw =>
            (hch w hw).trans hcpb.symm
          have hvpb' : G.Adj v pb := hcpb ▸ hc
          rcases hgp pb v hpb hvpb' with h | h
          · exact hN.ne_root_of_card_children_ne_two (by omega) h
          · exact absurd h.2 (by omega)
      exact key v hvX hvb fun x hx hxb h => hvonly x hx hxb ⟨hvX, h⟩
  · rintro ⟨hi, hii, s, ⟨⟨hsX, hsb⟩, hsonly⟩, hsuniq⟩
    obtain ⟨pa, hpa⟩ := hN.exists_parent ha
    obtain ⟨pb, hpb⟩ := hN.exists_parent hb
    have hpaX : pa ∉ X := hN.not_mem_of_adj hpa
    have hpbX : pb ∉ X := hN.not_mem_of_adj hpb
    have hspb : ReflTransGen G.Adj s pb := hN.reflTransGen_parent hb hpb hsX hsb
    have hpbS : pb ∈ ancestralSet G X b ∧ ∀ x ∈ X, x ≠ b → pb ∉ ancestralSet G X x :=
      ⟨⟨hpbX, .single hpb⟩, fun x hx hxb hγ => hsonly x hx hxb ⟨hsX, hspb.trans hγ.2⟩⟩
    have hS : ∀ v, (v ∈ ancestralSet G X b ∧ ∀ x ∈ X, x ≠ b → v ∉ ancestralSet G X x) →
        v = pb := fun v hv => (hsuniq v hv).trans (hsuniq pb hpbS).symm
    -- The only child of `pb` is `b`, so `pb` is a reticulation.
    have hchb : ∀ c, G.Adj pb c → c = b := by
      intro c hc
      by_contra hcb
      by_cases hcX : c ∈ X
      · exact hpbS.2 c hcX hcb ⟨hpbX, .single hc⟩
      · obtain ⟨x, hx, hcx⟩ := hN.exists_mem_reflTransGen c
        have hxb : x = b := by
          by_contra hxb
          exact hpbS.2 x hx hxb ⟨hpbX, ReflTransGen.head hc hcx⟩
        rw [hxb] at hcx
        exact hN.isAcyclic pb (TransGen.head' hc (hN.reflTransGen_parent hb hpb hcX hcx))
    have hret : IsReticulation G pb :=
      hN.isReticulation_of_card_children_eq_one hpbX (card_children_eq_one hpb hchb)
    -- `pa` is a parent of `pb`.
    have hpapb : ReflTransGen G.Adj pa pb :=
      hN.reflTransGen_parent hb hpb hpaX ((ancestralSet_subset_iff G hN ha hpa).1 hi.subset)
    have hne : pa ≠ pb := by
      intro h
      rw [h] at hpa
      exact hab (hchb a hpa)
    have harc : G.Adj pa pb := by
      obtain ⟨u, hpau, hupb⟩ :=
        TransGen.tail'_iff.1 ((reflTransGen_iff_eq_or_transGen.1 hpapb).resolve_left hne.symm)
      by_cases hu : u = pa
      · exact hu ▸ hupb
      · exfalso
        have huX : u ∉ X := hN.not_mem_of_adj hupb
        have hub : ReflTransGen G.Adj u b := ReflTransGen.head hupb (.single hpb)
        obtain ⟨x, hx, hxb, hux⟩ : ∃ x ∈ X, x ≠ b ∧ u ∈ ancestralSet G X x := by
          by_contra hall
          have := hS u ⟨⟨huX, hub⟩, fun x hx hxb hux => hall ⟨x, hx, hxb, hux⟩⟩
          rw [this] at hupb
          exact hN.isAcyclic.irrefl _ hupb
        refine hii ⟨x, hx, hxb, ssubset_iff_subset_not_subset.2
          ⟨(ancestralSet_subset_iff G hN ha hpa).2 (hpau.trans hux.2), ?_⟩⟩
        intro hsub
        have hupa := hN.reflTransGen_parent ha hpa huX (hsub hux).2
        exact hu (hN.eq_of_reflTransGen_of_reflTransGen hupa hpau)
    -- No grandparent of `b` is a reticulation.
    have hgp : ∀ p g, G.Adj p b → G.Adj g p → g = ρ ∨ IsTreeVertex G g := by
      intro p g hp hg
      rw [hN.parent_unique hb hp hpb] at hg
      have hgX : g ∉ X := hN.not_mem_of_adj hg
      by_cases hgρ : g = ρ
      · exact Or.inl hgρ
      · rcases hN.isTreeVertex_or_isReticulation g hgρ hgX with ht | hr
        · exact Or.inr ht
        · exfalso
          have hgS : g ∈ ancestralSet G X b ∧ ∀ x ∈ X, x ≠ b → g ∉ ancestralSet G X x := by
            refine ⟨⟨hgX, ReflTransGen.head hg (.single hpb)⟩, ?_⟩
            rintro x hx hxb ⟨-, hgx⟩
            rcases hgx.cases_head with h | ⟨c, hc, hcx⟩
            · exact hgX (h ▸ hx)
            · rw [eq_of_card_children_eq_one hr.2 hg hc] at hcx
              exact hpbS.2 x hx hxb ⟨hpbX, hcx⟩
          have := hS g hgS
          rw [this] at hg
          exact hN.isAcyclic.irrefl _ hg
    exact ⟨⟨ha, hb, hab, pa, pb, hpa, hpb, hret, harc⟩, hgp⟩

end Network

section FigTwo

/-- **The network of Fig. 2 of Bai, Erdős, Semple and Steel.** The digraph on the vertices
$0, 1, \dots, 10$, where $0, \dots, 6$ stand for $v_1, \dots, v_7$ and $7, \dots, 10$ for
$x_1, \dots, x_4$, with the twelve arcs $v_1 \to v_2$, $v_1 \to v_3$, $v_2 \to x_1$,
$v_2 \to v_6$, $v_3 \to v_4$, $v_3 \to v_5$, $v_4 \to v_6$, $v_4 \to x_2$, $v_5 \to v_7$,
$v_5 \to x_3$, $v_6 \to v_7$ and $v_7 \to x_4$.

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Section 2, Fig. 2 (the network $N$), stated there as a binary
phylogenetic network on $\{x_1, x_2, x_3, x_4\}$. -/
def figTwo : Digraph (Fin 11) where
  Adj u v := (u, v) ∈ ([(0, 1), (0, 2), (1, 7), (1, 5), (2, 3), (2, 4), (3, 5), (3, 8), (4, 6),
    (4, 9), (5, 6), (6, 10)] : List (Fin 11 × Fin 11))

instance : DecidableRel figTwo.Adj := fun u v => by
  unfold figTwo
  infer_instance

private theorem figTwo_lt {u v : Fin 11} (h : figTwo.Adj u v) : u < v := by
  revert u v
  decide

private theorem figTwo_isAcyclic : figTwo.IsAcyclic := by
  intro v hv
  have key : ∀ {u w : Fin 11}, TransGen figTwo.Adj u w → u < w := by
    intro u w h
    induction h with
    | single h => exact figTwo_lt h
    | tail _ h ih => exact ih.trans (figTwo_lt h)
  exact lt_irrefl v (key hv)

private theorem mem_of_reflTransGen {W : Type*} {G : Digraph W} {D : Set W}
    (hD : ∀ u w, u ∈ D → G.Adj u w → w ∈ D) {u w : W} (hu : u ∈ D)
    (h : ReflTransGen G.Adj u w) : w ∈ D := by
  induction h with
  | refl => exact hu
  | tail _ h ih => exact hD _ _ ih h

/-- **A binary network in which a reticulated cherry fails the uniqueness condition.** Let $N$ be
the network of Fig. 2 of Bai, Erdős, Semple and Steel (`figTwo`), on the vertices
$v_1, \dots, v_7, x_1, \dots, x_4$, with root $v_1$ and leaves $x_1, \dots, x_4$, and for a leaf
$y$ let $\gamma(y)$ be the set of non-leaf vertices from which $y$ is reachable. Then:
- $N$ is a binary phylogenetic network on $\{x_1, x_2, x_3, x_4\}$;
- $\{x_3, x_4\}$ is a reticulated cherry with reticulation leaf $x_4$: the parent $v_7$ of $x_4$ is
  a reticulation and a child of the parent $v_5$ of $x_3$;
- it is not true that exactly one vertex lies in $\gamma(x_4)$ but in no $\gamma(x)$ with
  $x \ne x_4$ a leaf;
- $v_6$ and $v_7$ are reticulations and $v_6 \to v_7$ is an arc (a stack).

Source: A. Bai, P. L. Erdős, C. Semple and M. Steel, "Defining phylogenetic networks using ancestral
profiles", arXiv:2012.00109v1 (2020), Section 2, Fig. 2 (the network), and the Appendix (its use
with the leaves $x_3$ and $x_4$), stated there for phylogenetic networks whose reticulations have
in-degree at least $2$. The verification is derived here. -/
theorem figTwo_isReticulatedCherry :
    IsBinary figTwo 0 {7, 8, 9, 10} ∧ IsReticulatedCherry figTwo {7, 8, 9, 10} 9 10 ∧
      (¬ ∃! v, v ∈ ancestralSet figTwo {7, 8, 9, 10} 10 ∧
        ∀ x ∈ ({7, 8, 9, 10} : Finset (Fin 11)), x ≠ 10 →
          v ∉ ancestralSet figTwo {7, 8, 9, 10} x) ∧
      IsReticulation figTwo 5 ∧ IsReticulation figTwo 6 ∧ figTwo.Adj 5 6 := by
  have hN : IsNetwork figTwo 0 {7, 8, 9, 10} :=
    { isAcyclic := figTwo_isAcyclic
      parentsOf_root := by decide
      card_children_root := by decide
      mem_iff := by decide
      card_parentsOf_of_mem := by decide
      isTreeVertex_or_isReticulation := by decide }
  -- Neither `v₆` nor `v₇` reaches a leaf other than `x₄`.
  have hD : ∀ u w, u ∈ (({5, 6, 10} : Finset (Fin 11)) : Set (Fin 11)) → figTwo.Adj u w →
      w ∈ (({5, 6, 10} : Finset (Fin 11)) : Set (Fin 11)) := by
    simp only [Finset.mem_coe]
    decide
  have honly : ∀ v ∈ ({5, 6} : Finset (Fin 11)),
      v ∈ ancestralSet figTwo {7, 8, 9, 10} 10 ∧
        ∀ x ∈ ({7, 8, 9, 10} : Finset (Fin 11)), x ≠ 10 →
          v ∉ ancestralSet figTwo {7, 8, 9, 10} x := by
    intro v hv
    have h6 : ReflTransGen figTwo.Adj 6 10 := .single (by decide)
    have hvD : v ∈ (({5, 6, 10} : Finset (Fin 11)) : Set (Fin 11)) := by
      simp only [Finset.mem_coe]
      revert v
      decide
    refine ⟨⟨by revert v; decide, ?_⟩, ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ReflTransGen.head (by decide) h6
      · rw [Finset.mem_singleton.1 hv]
        exact h6
    · rintro x hx hx10 ⟨-, hvx⟩
      have := mem_of_reflTransGen hD hvD hvx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at this
      clear hvx
      revert x
      decide
  refine ⟨⟨hN, by decide⟩, ⟨by decide, by decide, by decide, 4, 6, by decide, by decide,
    by decide, by decide⟩, ?_, by decide, by decide, by decide⟩
  rintro ⟨w, -, hw⟩
  have h5 := hw 5 (honly 5 (by decide))
  have h6 := hw 6 (honly 6 (by decide))
  exact absurd (h5.trans h6.symm) (by decide)

end FigTwo

end Domains.Biology.Phylogenetics.AncestralSets
