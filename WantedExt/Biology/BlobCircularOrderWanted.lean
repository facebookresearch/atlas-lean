/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import MathlibExt.Combinatorics.SimpleGraph.PolygonalDrawing
public import MathlibExt.Topology.Inside

/-! # Circular orders of outer-labeled planar blobs

A multigraph drawn in the plane without crossings leaves one unbounded region of the plane, the
unbounded face, whose topological boundary is the frontier of the drawing. Rhodes, Baños, Xu and
Ané show that when a biconnected graph can be drawn with a given set `V₀` of vertices on the
frontier, all such drawings arrange `V₀` in the same circular order, up to reversal. Applied to
the blobs of a phylogenetic network, with `V₀` their articulation nodes, this gives each
outer-labeled planar blob a circular order of its articulation nodes. For a blob of a binary
network the circular orders of the induced four-taxon networks with a four-blob determine it.

Drawings use polygonal arcs, as in Diestel's *Graph Theory*, which the source follows. A circular
order of a set, up to rotation and reversal, is recorded by its separations: for four distinct
elements, whether `a` and `c` separate `b` from `d`. Two circular orders agree exactly when they
have the same separations. -/

@[expose] public section

open Graph Set
open SimpleGraph.PolygonalDrawing (Plane PolygonalLine)
open Domains.Biology.Phylogenetics.TreeOfBlobs

namespace WantedExt.Biology.BlobCircularOrderWanted

variable {α β : Type*}

/-! ## Plane drawings of multigraphs -/

/-- A drawing of a multigraph in the plane: a point for each vertex and the point set of the arc
drawn for each edge. `PlaneDrawing.IsPlaneFor` says when it is a drawing without crossings. -/
structure PlaneDrawing (α β : Type*) where
  /-- The point at which each vertex is drawn. -/
  pos : α → Plane
  /-- The point set of the arc drawn for each edge. -/
  arc : β → Set Plane

namespace PlaneDrawing

variable (D : PlaneDrawing α β) (G : Graph α β)

/-- `D` is a plane drawing of `G`: distinct vertices of `G` are drawn at distinct points, the arc
of an edge with ends `x` and `y` is a simple polygonal line from the point of `x` to the point of
`y`, no arc passes through the point of a vertex other than its ends, and the arcs of distinct
edges meet only at points of vertices. A simple polygonal line has distinct ends, so a graph with
a loop has no plane drawing in this sense. -/
def IsPlaneFor : Prop :=
  InjOn D.pos V(G) ∧
    (∀ ⦃e x y⦄, G.IsLink e x y →
      ∃ L : PolygonalLine (D.pos x) (D.pos y), L.IsSimple ∧ L.carrier = D.arc e) ∧
    (∀ ⦃e x y⦄, G.IsLink e x y → ∀ v ∈ V(G), D.pos v ∈ D.arc e → v = x ∨ v = y) ∧
    ∀ e ∈ E(G), ∀ f ∈ E(G), e ≠ f →
      Disjoint (D.arc e \ D.pos '' V(G)) (D.arc f \ D.pos '' V(G))

/-- The points of the plane that the drawing of `G` occupies: the points of its vertices and the
arcs of its edges. -/
def image : Set Plane :=
  D.pos '' V(G) ∪ ⋃ e ∈ E(G), D.arc e

/-- The **unbounded face** of the drawing of `G`: the points off the drawing whose connected
component in its complement is unbounded. For a finite graph it is the one unbounded component of
the complement. -/
def unboundedFace : Set Plane :=
  (D.image G ∪ (D.image G).inside)ᶜ

/-- The **frontier** of the drawing of `G` (Rhodes–Baños–Xu–Ané, Definition 7): the topological
boundary of its unbounded face. -/
def frontierSet : Set Plane :=
  frontier (D.unboundedFace G)

/-- The drawing of `G` is **outer-labeled planar for `V₀`** (Rhodes–Baños–Xu–Ané, Definition 8)
when it is a plane drawing and every vertex in `V₀` is drawn on its frontier. -/
def IsOuterLabeledFor (V₀ : Set α) : Prop :=
  D.IsPlaneFor G ∧ ∀ v ∈ V₀, D.pos v ∈ D.frontierSet G

/-- In the drawing of `G`, the vertices `a` and `c` **separate `b` from `d` along the frontier**:
no walk from `b` to `d` that uses only edges whose arcs lie in the frontier avoids `a` and `c`.
When the frontier is a cycle of `G` through four distinct vertices `a, b, c, d`, as it is for a
biconnected graph, this says that `a` and `c` separate `b` from `d` in the circular order in which
the frontier passes through them. -/
def FrontierSeparates (a c b d : α) : Prop :=
  ¬ Relation.ReflTransGen
    (fun u w ↦ u ≠ a ∧ u ≠ c ∧ w ≠ a ∧ w ≠ c ∧
      ∃ e, G.IsLink e u w ∧ D.arc e ⊆ D.frontierSet G) b d

end PlaneDrawing

/-- A multigraph is **biconnected** when it is connected and has no cut vertex: deleting any one
vertex leaves a graph whose vertices are still pairwise joined. -/
def IsBiconnected (G : Graph α β) : Prop :=
  G.toSimpleGraph.Connected ∧ ∀ v ∈ V(G), (G.deleteVerts {v}).toSimpleGraph.Preconnected

/-! ## Blobs, articulation nodes and taxon blocks -/

/-- A **blob** of a multigraph `N` in the sense of Rhodes–Baños–Xu–Ané (Section 2.2): a maximal
biconnected subgraph. Unlike `Graph.IsBlob`, a maximal connected subgraph without cut edges, two
cycles that share only a vertex lie in two different blobs. -/
def IsBiconnectedBlob (N B : Graph α β) : Prop :=
  Maximal (fun H : Graph α β ↦ H ≤ N ∧ IsBiconnected H) B

/-- The **articulation nodes** of a subgraph `B` of `N`, where `L` is the set of leaves of `N`
(Rhodes–Baños–Xu–Ané, Section 2.2): the vertices of `B` that are leaves or are ends of an edge of
`N` not in `B`. -/
def articulationNodes (N B : Graph α β) (L : Set α) : Set α :=
  {v | v ∈ V(B) ∧ (v ∈ L ∨ ∃ e, N.Inc e v ∧ e ∉ E(B))}

/-- The taxon `x`, at the leaf `leaf x`, lies in the **taxon block** of the vertex `v` of the
subgraph `B` of `N` (Rhodes–Baños–Xu–Ané, Definition 5): a walk in `N` from `v` to the leaf of
`x` avoids the edges of `B`. -/
def InTaxonBlock {X : Type*} (N B : Graph α β) (leaf : X → α) (v : α) (x : X) : Prop :=
  Relation.ReflTransGen (fun u w ↦ ∃ e, N.IsLink e u w ∧ e ∉ E(B)) v (leaf x)

/-- A **`B`-informative** four-taxon set (Rhodes–Baños–Xu–Ané, Definition 10): four taxa, each in
the taxon block of an articulation node of `B`, no two in the same block. -/
def IsInformative {X : Type*} (N B : Graph α β) (leaf : X → α) (Q : Finset X) : Prop :=
  Q.card = 4 ∧
    (∀ x ∈ Q, ∃ v ∈ articulationNodes N B (range leaf), InTaxonBlock N B leaf v x) ∧
    ∀ x ∈ Q, ∀ y ∈ Q, ∀ v ∈ articulationNodes N B (range leaf),
      InTaxonBlock N B leaf v x → InTaxonBlock N B leaf v y → x = y

/-- A **full `B`-informative collection** of four-taxon sets (Rhodes–Baños–Xu–Ané,
Definition 10): `B`-informative sets such that for any four distinct articulation nodes of `B`
one of them has a taxon in the block of each. -/
def IsFullInformative {X : Type*} (N B : Graph α β) (leaf : X → α) (C : Set (Finset X)) :
    Prop :=
  (∀ Q ∈ C, IsInformative N B leaf Q) ∧
    ∀ v₁ ∈ articulationNodes N B (range leaf), ∀ v₂ ∈ articulationNodes N B (range leaf),
      ∀ v₃ ∈ articulationNodes N B (range leaf), ∀ v₄ ∈ articulationNodes N B (range leaf),
        [v₁, v₂, v₃, v₄].Nodup → ∃ Q ∈ C, ∀ v ∈ [v₁, v₂, v₃, v₄],
          ∃ x ∈ Q, InTaxonBlock N B leaf v x

/-! ## Circular orders of a listing -/

/-- Cyclic betweenness of positions: going up from `i` and wrapping around, `j` comes strictly
before `k`. -/
def CyclicBetween {m : ℕ} (i j k : Fin m) : Prop :=
  (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)

/-- In the circular order of the listing `σ`, the elements `a` and `c` separate `b` from `d`:
exactly one of `b` and `d` comes between `a` and `c` going up from `a` and wrapping around. -/
def ListingSeparates {γ : Type*} {m : ℕ} (σ : Fin m → γ) (a c b d : γ) : Prop :=
  ∃ i j k l, σ i = a ∧ σ j = b ∧ σ k = c ∧ σ l = d ∧
    (CyclicBetween i j k ↔ ¬ CyclicBetween i l k)

/-! ## Induced networks of a rooted binary network -/

namespace RootedBinaryNetworkInduced

variable {X V E : Type*} [Finite V] [Finite E]

/-- `v` lies on every directed path from the root to a leaf of a taxon in `S`. -/
def IsOnEveryRootPathTo (N : RootedBinaryNetwork X V E) (S : Set X) (v : V) : Prop :=
  ∀ x ∈ S, ∀ p ∈ N.toDigraph.paths, p.head? = some N.root → p.getLast? = some (N.leaf x) →
    v ∈ p

/-- `v` is the **lowest stable ancestor** of the taxa in `S`: it lies on every directed path from
the root to their leaves, below every other node that does. -/
def IsLSAOf (N : RootedBinaryNetwork X V E) (S : Set X) (v : V) : Prop :=
  IsOnEveryRootPathTo N S v ∧
    ∀ u, IsOnEveryRootPathTo N S u → u ≠ v → Relation.TransGen N.toDigraph.Adj u v

/-- The multigraph of the **induced rooted network** on the taxa in `S`
(Rhodes–Baños–Xu–Ané, Section 5): the nodes below the lowest stable ancestor of `S`, that lowest
stable ancestor included, that are ancestral to the leaf of a taxon in `S`, with the edges of the
network between them. Nodes of degree two are kept rather than suppressed. -/
def inducedGraph (N : RootedBinaryNetwork X V E) (S : Set X) : Graph V E :=
  N.toGraph.induce
    {v | (∃ w, IsLSAOf N S w ∧ Relation.ReflTransGen N.toDigraph.Adj w v) ∧
      ∃ x ∈ S, Relation.ReflTransGen N.toDigraph.Adj v (N.leaf x)}

/-- `H` is a **four-blob** of the induced network on `S`: a blob of it with exactly four
articulation nodes, the leaves of the taxa in `S` counting as leaves. -/
def IsInducedFourBlob (N : RootedBinaryNetwork X V E) (S : Set X) (H : Graph V E) : Prop :=
  (inducedGraph N S).IsBlob H ∧ (articulationNodes (inducedGraph N S) H (N.leaf '' S)).ncard = 4

end RootedBinaryNetworkInduced

open RootedBinaryNetworkInduced

/-! ## The theorems -/

/-- **The frontier of an outer-labeled planar biconnected graph induces a unique circular order.**
Let `G` be a finite biconnected graph, without loops or parallel edges, `V₀` a set of its vertices,
and `D`, `D'` two plane drawings of `G` with every vertex of `V₀` on the frontier. Then for any four
distinct `a, b, c, d` in `V₀`, the vertices `a` and `c` separate `b` from `d` along the frontier of
`D` exactly when they do along the frontier of `D'`. The source's proof notes that the frontier of a
plane drawing of a biconnected graph is a cycle (R. Diestel, *Graph Theory*, 5th edition, Graduate
Texts in Mathematics 173, Springer, 2017, Proposition 4.2.6), whose circular order through `V₀` the
source compares; the separations of four vertices are those of that circular order.

The hypothesis `V₀ ⊆ V(G)` is the source's, and the conclusion does not need it: when one of
`a, b, c, d` is not a vertex of `G`, the two sides of the equivalence are both true or both false.

Source: John A. Rhodes, Hector Baños, Jingcheng Xu and Cécile Ané, "Identifying circular orders
for blobs in phylogenetic networks", Advances in Applied Mathematics 163 (2025), 102804,
https://doi.org/10.1016/j.aam.2024.102804; numbering of arXiv:2402.11693v2, Definitions 6–8 and
Theorem 4.1. -/
theorem_wanted frontierSeparates_iff_of_isBiconnected [Finite α] [Finite β] (G : Graph α β)
    [G.Simple] (hG : IsBiconnected G) (V₀ : Set α) (_hV₀ : V₀ ⊆ V(G)) (D D' : PlaneDrawing α β)
    (hD : D.IsOuterLabeledFor G V₀) (hD' : D'.IsOuterLabeledFor G V₀) {a b c d : α}
    (ha : a ∈ V₀) (hb : b ∈ V₀) (hc : c ∈ V₀) (hd : d ∈ V₀) (habcd : [a, b, c, d].Nodup) :
    D.FrontierSeparates G a c b d ↔ D'.FrontierSeparates G a c b d

/-- **An outer-labeled planar blob has a unique circular order of its articulation nodes.** Let `N`
be a finite multigraph, `L` a set of its vertices, and `B` a blob of `N`, a maximal biconnected
subgraph, whose articulation nodes are its vertices in `L` and its vertices at an edge of `N`
outside `B`. Then all plane drawings of `B` with its articulation nodes on the frontier induce the
same circular order of the articulation nodes: for any four distinct articulation nodes `a, b, c, d`
and any two such drawings `D` and `D'`, the nodes `a` and `c` separate `b` from `d` along the
frontier of `D` exactly when they do along the frontier of `D'`.

The source states this for the blobs of phylogenetic networks, with `L` the set of their leaves.
Here `N` is any finite multigraph, such as the undirected multigraph of a rooted or semidirected
network, and `L` any set of its vertices. Several edges may join two nodes of `N`, as in the
networks of `RootedBinaryNetwork`. The source does not prove this for blobs with parallel edges; its
Theorem 4.1 is for graphs. A loop of `N` at a node of `B` lies in `B`, which then has no plane
drawing, so `N` may have loops.

Source: John A. Rhodes, Hector Baños, Jingcheng Xu and Cécile Ané, "Identifying circular orders
for blobs in phylogenetic networks", Advances in Applied Mathematics 163 (2025), 102804,
https://doi.org/10.1016/j.aam.2024.102804; numbering of arXiv:2402.11693v2, Section 2.2 and
Corollary 4.2. -/
theorem_wanted blob_frontierSeparates_iff [Finite α] [Finite β] (N : Graph α β) (L : Set α)
    (B : Graph α β) (hB : IsBiconnectedBlob N B) (D D' : PlaneDrawing α β)
    (hD : D.IsOuterLabeledFor B (articulationNodes N B L))
    (hD' : D'.IsOuterLabeledFor B (articulationNodes N B L)) {a b c d : α}
    (ha : a ∈ articulationNodes N B L) (hb : b ∈ articulationNodes N B L)
    (hc : c ∈ articulationNodes N B L) (hd : d ∈ articulationNodes N B L)
    (habcd : [a, b, c, d].Nodup) :
    D.FrontierSeparates B a c b d ↔ D'.FrontierSeparates B a c b d

/-- **Four-taxon circular orders determine the circular order of a binary blob.** Let `N` be a
rooted binary phylogenetic network, `B` a blob of its semidirected network `N⁻`, and `D` a plane
drawing of `B` with its articulation nodes on the frontier, so that `B` is outer-labeled planar. Let
`C` be a full `B`-informative collection of four-taxon sets, and `σ` a listing of the articulation
nodes of `B` without repetition. Suppose that the circular order of `σ` agrees with the four-taxon
information on the sets of `C` whose induced network has a four-blob `H`: for distinct taxa
`x, y, z, w` of such a set, in the blocks of the articulation nodes `v_x, v_y, v_z, v_w` of `B`
and `h_x, h_y, h_z, h_w` of `H`, the nodes `v_x` and `v_z` separate `v_y` from `v_w` in `σ`
exactly when `h_x` and `h_z` separate `h_y` from `h_w` along the frontier of every plane drawing
of `H` with its articulation nodes on the frontier. Then the circular order of `σ` is the one
induced by `D`: for any four distinct articulation nodes `a, b, c, d`, the nodes `a` and `c`
separate `b` from `d` in `σ` exactly when they do along the frontier of `D`.

Only the sets that induce a four-blob are used, as in the source's proof. The source's binary blob
is read as a blob of a binary network. For binary networks the source's non-trivial blobs, maximal
biconnected subgraphs, are those of `Graph.IsBlob`, maximal connected subgraphs without cut edges
(Section 2.2 of the source), and the latter are used. The induced networks here are the source's
induced rooted networks with their nodes of degree two kept rather than suppressed, and the circular
order of an induced network with a four-blob is taken to be that of its four-blob. The source shows
that the four-taxon circular order information is compatible with no circular order other than the
one induced by the blob's drawings; the theorem states this.

Source: John A. Rhodes, Hector Baños, Jingcheng Xu and Cécile Ané, "Identifying circular orders
for blobs in phylogenetic networks", Advances in Applied Mathematics 163 (2025), 102804,
https://doi.org/10.1016/j.aam.2024.102804; numbering of arXiv:2402.11693v2, Section 5,
Definitions 10 and 11 and Theorem 5.3. -/
theorem_wanted circularOrder_eq_of_fourTaxonOrders {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (B : Graph V (Option E)) (hB : N.semidirected.graph.IsBlob B)
    (C : Set (Finset X)) (hC : IsFullInformative N.semidirected.graph B N.leaf C) {m : ℕ}
    (σ : Fin m → V) (hσ : Function.Injective σ)
    (hσB : range σ = articulationNodes N.semidirected.graph B (range N.leaf))
    (hagree : ∀ Q ∈ C, ∀ H : Graph V E, IsInducedFourBlob N Q H →
      ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, [x, y, z, w].Nodup →
      ∀ vx vy vz vw hx hy hz hw : V,
        vx ∈ range σ → vy ∈ range σ → vz ∈ range σ → vw ∈ range σ →
        InTaxonBlock N.semidirected.graph B N.leaf vx x →
        InTaxonBlock N.semidirected.graph B N.leaf vy y →
        InTaxonBlock N.semidirected.graph B N.leaf vz z →
        InTaxonBlock N.semidirected.graph B N.leaf vw w →
        hx ∈ articulationNodes (inducedGraph N Q) H (N.leaf '' Q) →
        hy ∈ articulationNodes (inducedGraph N Q) H (N.leaf '' Q) →
        hz ∈ articulationNodes (inducedGraph N Q) H (N.leaf '' Q) →
        hw ∈ articulationNodes (inducedGraph N Q) H (N.leaf '' Q) →
        InTaxonBlock (inducedGraph N Q) H N.leaf hx x →
        InTaxonBlock (inducedGraph N Q) H N.leaf hy y →
        InTaxonBlock (inducedGraph N Q) H N.leaf hz z →
        InTaxonBlock (inducedGraph N Q) H N.leaf hw w →
        ∀ DH : PlaneDrawing V E,
          DH.IsOuterLabeledFor H (articulationNodes (inducedGraph N Q) H (N.leaf '' Q)) →
          (ListingSeparates σ vx vz vy vw ↔ DH.FrontierSeparates H hx hz hy hw))
    (D : PlaneDrawing V (Option E))
    (hD : D.IsOuterLabeledFor B (articulationNodes N.semidirected.graph B (range N.leaf)))
    {a b c d : V} (ha : a ∈ range σ) (hb : b ∈ range σ) (hc : c ∈ range σ) (hd : d ∈ range σ)
    (habcd : [a, b, c, d].Nodup) :
    ListingSeparates σ a c b d ↔ D.FrontierSeparates B a c b d

end WantedExt.Biology.BlobCircularOrderWanted
