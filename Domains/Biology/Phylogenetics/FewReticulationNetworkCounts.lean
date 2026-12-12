/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tree-child and normal phylogenetic networks with few reticulations

A binary phylogenetic network is a rooted connected directed acyclic graph without double edges
whose vertices are a unique root (in-degree $0$, out-degree $2$), leaves (in-degree $1$,
out-degree $0$), tree vertices (in-degree $1$, out-degree $2$) and reticulation vertices
(in-degree $2$, out-degree $1$). It is *tree-child* when no reticulation is the child of a
reticulation and every tree vertex has a child that is not a reticulation, and *normal* when it
is tree-child and no edge joins two vertices that a directed path of length at least $2$ already
joins. A network with $\ell$ leaves and $k$ reticulations has $2\ell + 2k - 1$ vertices.

Fuchs, Gittenberger and Mansouri count these networks in two ways: $T_{k,n}$ and $N_{k,n}$ count
the vertex-labelled tree-child and normal networks with $n$ vertices and $k$ reticulations, and
$\tilde T_{k,\ell}$ and $\tilde N_{k,\ell}$ the leaf-labelled ones with $\ell$ leaves.

## Main definitions

* `inDegree`, `outDegree`: the numbers of parents and of children of a vertex;
* `IsNetwork`, `IsTreeChild`, `IsNormal`: the three classes of networks, on a vertex type whose
  elements are the labels;
* `reticulationCount`, `leafCount`: the numbers of reticulations and of leaves;
* `vertexLabelledTreeChildCount`, `vertexLabelledNormalCount`: $T_{k,n}$ and $N_{k,n}$, the
  numbers of such networks on the labels $1, \dots, n$ with $k$ reticulations;
* `LeafLabelled`, `LeafLabelledIso`, `leafLabelledTreeChildCount`,
  `leafLabelledNormalCount`: $\tilde T_{k,\ell}$ and $\tilde N_{k,\ell}$, the numbers of such
  networks with $\ell$ labelled leaves, up to isomorphisms that fix the labels;
* `relabellings`, `labelSymmetries`: the leaf-labelled networks a network admits, and the
  permutations of the labels that leave one of them unchanged.

The page's counting results are stated in
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted`.

The tree-child networks of `WantedExt.Biology.TreeChildNetworkGrowthWanted` follow the other
common convention, a root of out-degree $1$ above the network, and their counts are indexed by
the number of non-root vertices; the two conventions count different objects, and no proved
library may import `WantedExt`.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, Section 1 (the definitions and
  the notation for the four counts) and the Appendix (the labelling theorem).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

/-- The number of parents of a vertex of a directed graph. -/
noncomputable def inDegree {V : Type*} (G : Digraph V) (v : V) : ℕ :=
  Nat.card {u : V // G.Adj u v}

/-- The number of children of a vertex of a directed graph. -/
noncomputable def outDegree {V : Type*} (G : Digraph V) (v : V) : ℕ :=
  Nat.card {w : V // G.Adj v w}

/-- **A binary phylogenetic network with a given root.** A directed acyclic graph in which
every vertex is reachable from the root `r`, the root has in-degree $0$ and
out-degree $2$, and every other vertex is a leaf (in-degree $1$, out-degree $0$), a tree vertex
(in-degree $1$, out-degree $2$) or a reticulation vertex (in-degree $2$, out-degree $1$).
Adjacency is a relation, so there are no double edges. Finiteness is not asked for here; the
counts below take their networks on `Fin n`.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the definition of a binary phylogenetic network, items (a)–(d)). -/
def IsNetwork {V : Type*} (G : Digraph V) (r : V) : Prop :=
  G.IsAcyclic ∧ (∀ v, Relation.ReflTransGen G.Adj r v) ∧
    inDegree G r = 0 ∧ outDegree G r = 2 ∧
    ∀ v, v ≠ r →
      (inDegree G v = 1 ∧ (outDegree G v = 0 ∨ outDegree G v = 2)) ∨
        (inDegree G v = 2 ∧ outDegree G v = 1)

/-- **A reticulation vertex.** A vertex of in-degree $2$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1, item (d). -/
def IsReticulation {V : Type*} (G : Digraph V) (v : V) : Prop :=
  inDegree G v = 2

/-- **A tree-child network.** A phylogenetic network in which no reticulation vertex is the
child of a reticulation vertex and every tree vertex has a child that is not a reticulation
vertex; equivalently, every vertex with a child has a child that is not a reticulation.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (tree-child networks, after Cardona, Rosselló and Valiente). -/
def IsTreeChild {V : Type*} (G : Digraph V) (r : V) : Prop :=
  IsNetwork G r ∧ ∀ v, outDegree G v ≠ 0 → ∃ w, G.Adj v w ∧ ¬ IsReticulation G w

/-- **A normal network.** A tree-child network in which no edge joins two vertices that a
directed path of length at least $2$ already joins.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (normal networks, after Willson). -/
def IsNormal {V : Type*} (G : Digraph V) (r : V) : Prop :=
  IsTreeChild G r ∧ ∀ u v w, G.Adj u v → G.Adj u w → Relation.TransGen G.Adj w v → False

/-- **The number of reticulation vertices.**

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $k$). -/
noncomputable def reticulationCount {V : Type*} (G : Digraph V) : ℕ :=
  Nat.card {v : V // IsReticulation G v}

/-- **The number of leaves.** The vertices with no outgoing edge.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1, item (b). -/
noncomputable def leafCount {V : Type*} (G : Digraph V) : ℕ :=
  Nat.card {v : V // outDegree G v = 0}

/-- **$T_{k,n}$, the number of vertex-labelled tree-child networks.** The tree-child networks
with $k$ reticulation vertices whose $n$ vertices are bijectively labelled by $1, \dots, n$,
counted once for each adjacency relation on those labels together with its root.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $T_{k,n}$, and "vertex-labeled" for a bijective labelling of all
vertices). -/
noncomputable def vertexLabelledTreeChildCount (k n : ℕ) : ℕ :=
  Nat.card {p : Digraph (Fin n) × Fin n //
    IsTreeChild p.1 p.2 ∧ reticulationCount p.1 = k}

/-- **$N_{k,n}$, the number of vertex-labelled normal networks.** The normal networks with $k$
reticulation vertices whose $n$ vertices are bijectively labelled by $1, \dots, n$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $N_{k,n}$). -/
noncomputable def vertexLabelledNormalCount (k n : ℕ) : ℕ :=
  Nat.card {p : Digraph (Fin n) × Fin n //
    IsNormal p.1 p.2 ∧ reticulationCount p.1 = k}

/-- **A leaf-labelled network on $m$ vertices with $\ell$ labelled leaves.** A graph on `Fin m`
with a root and an injection of the labels $1, \dots, \ell$ onto its leaves.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 ("leaf-labeled if the leaves are bijectively labeled"). -/
def LeafLabelled (m ℓ : ℕ) : Type :=
  {p : Digraph (Fin m) × Fin m × (Fin ℓ → Fin m) //
    Function.Injective p.2.2 ∧ ∀ v, outDegree p.1 v = 0 ↔ ∃ i, p.2.2 i = v}

/-- **Isomorphism of leaf-labelled networks.** A bijection of the vertices that carries one
graph to the other and fixes the root and every labelled leaf.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (leaf-labelled networks are counted up to such isomorphism). -/
def LeafLabelledIso {m ℓ : ℕ} (p q : LeafLabelled m ℓ) : Prop :=
  ∃ e : Fin m ≃ Fin m, e p.val.2.1 = q.val.2.1 ∧ (∀ i, e (p.val.2.2 i) = q.val.2.2 i) ∧
    ∀ u v, p.val.1.Adj u v ↔ q.val.1.Adj (e u) (e v)

/-- **$\tilde T_{k,\ell}$, the number of leaf-labelled tree-child networks.** The tree-child
networks with $k$ reticulation vertices and $\ell$ bijectively labelled leaves, counted up to
isomorphisms fixing the root and the labels. Such a network has $2\ell + 2k - 1$ vertices.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $\tilde T_{k,\ell}$). -/
noncomputable def leafLabelledTreeChildCount (k ℓ : ℕ) : ℕ :=
  Nat.card (Quot fun p q : {x : LeafLabelled (2 * ℓ + 2 * k - 1) ℓ //
    IsTreeChild x.val.1 x.val.2.1 ∧ reticulationCount x.val.1 = k} =>
      LeafLabelledIso p.val q.val)

/-- **$\tilde N_{k,\ell}$, the number of leaf-labelled normal networks.** The normal networks
with $k$ reticulation vertices and $\ell$ bijectively labelled leaves, counted up to
isomorphisms fixing the root and the labels.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $\tilde N_{k,\ell}$). -/
noncomputable def leafLabelledNormalCount (k ℓ : ℕ) : ℕ :=
  Nat.card (Quot fun p q : {x : LeafLabelled (2 * ℓ + 2 * k - 1) ℓ //
    IsNormal x.val.1 x.val.2.1 ∧ reticulationCount x.val.1 = k} =>
      LeafLabelledIso p.val q.val)

/-- **The leaf labellings a network admits.** For a graph on `Fin m` with a root and a labelling
of its leaves by $1, \dots, \ell$, the leaf-labelled networks obtained by relabelling the leaves
along a permutation, counted up to isomorphism: the set $P(N)$ of the source.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix (the set $P(N)$ of leaf-labelled networks generated from $N$). -/
noncomputable def relabellings {m ℓ : ℕ} (p : LeafLabelled m ℓ) : ℕ :=
  Nat.card (Quot fun π σ : Equiv.Perm (Fin ℓ) =>
    LeafLabelledIso ⟨(p.val.1, p.val.2.1, p.val.2.2 ∘ π), p.2.1.comp π.injective,
        by simpa using fun v => (p.2.2 v).trans ⟨fun ⟨i, hi⟩ => ⟨π.symm i, by simpa using hi⟩,
          fun ⟨i, hi⟩ => ⟨π i, hi⟩⟩⟩
      ⟨(p.val.1, p.val.2.1, p.val.2.2 ∘ σ), p.2.1.comp σ.injective,
        by simpa using fun v => (p.2.2 v).trans ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩,
          fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩⟩)

/-- **The label permutations a leaf-labelled network admits.** The permutations $\pi$ of the
labels for which relabelling along $\pi$ gives an isomorphic leaf-labelled network: the set
$F(\tilde N)$ of the source.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix (the set $F(\tilde N)$ of permutations leaving the network unchanged). -/
noncomputable def labelSymmetries {m ℓ : ℕ} (p : LeafLabelled m ℓ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin ℓ) //
    ∃ e : Fin m ≃ Fin m, e p.val.2.1 = p.val.2.1 ∧ (∀ i, e (p.val.2.2 (π i)) = p.val.2.2 i) ∧
      ∀ u v, p.val.1.Adj u v ↔ p.val.1.Adj (e u) (e v)}

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
