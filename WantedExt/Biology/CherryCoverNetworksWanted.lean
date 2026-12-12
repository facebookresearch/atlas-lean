/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Cherry covers characterize tree-based and orchard networks

Van Iersel, Janssen, Jones, Murakami and Zeh characterize non-binary tree-based networks and
orchard networks by covers of the bulged version of the network with cherry shapes and
reticulated cherry shapes (arXiv:2004.07677). A network is a finite directed acyclic graph with a
root of indegree `0` and outdegree `1`, leaves of indegree `1` and outdegree `0` labelled
bijectively by the taxa, and other vertices of indegree `1` (tree vertices) or outdegree `1`
(reticulations) but not both. Its bulged version replaces the outgoing arc of each reticulation of
indegree `k` by `k - 1` parallel edges.

Networks live on a vertex set inside an ambient type, so that reducing a cherry or a reticulated
cherry deletes vertices without changing types. Resolutions of a network are networks on vertex
sets of natural numbers that contract onto it.

Two readings differ from the source as printed. A *reticulation* is always a reticulation of the
network: the source also calls a vertex of the bulged version a reticulation when it has indegree
at least `2` there, which would include a tree vertex below a reticulation of indegree at least
`3`, and then the characterization of tree-based networks fails. And the source's "network on a
single leaf" that orchard networks reduce to is the network consisting of the root edge into one
leaf (the base case of its proof of Theorem 2): a network with one leaf can contain reticulations,
and such a network has no acyclic cherry cover.
-/

namespace WantedExt.Biology.CherryCoverNetworksWanted

open Finset

/-- **Network data**: a finite vertex set `verts` in an ambient type `V`, a finite set `arcs` of
arcs `(u, v)` from parent `u` to child `v` (a relation, so there are no parallel arcs), a root, a
finite taxon set `taxa` and a leaf map `leaf`, meaningful on `taxa`. `IsNetwork` says when the data
form a network.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
structure NetworkData (V X : Type*) where
  /-- The vertices. -/
  verts : Finset V
  /-- The arcs, from parent to child. -/
  arcs : Finset (V × V)
  /-- The root. -/
  root : V
  /-- The taxa. -/
  taxa : Finset X
  /-- The leaf of each taxon. -/
  leaf : X → V

namespace NetworkData

variable {V X : Type*} [DecidableEq V] [DecidableEq X]

/-- **Indegree** of `v`: the number of arcs into `v`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def indeg (N : NetworkData V X) (v : V) : ℕ :=
  (N.arcs.filter fun a => a.2 = v).card

/-- **Outdegree** of `v`: the number of arcs out of `v`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def outdeg (N : NetworkData V X) (v : V) : ℕ :=
  (N.arcs.filter fun a => a.1 = v).card

/-- **Network** (Section 2). Arcs join vertices; there is no directed cycle; the root is a vertex
of indegree `0` and outdegree `1` and the only vertex of indegree `0`; the leaf map is injective
on the taxa and its image is the set of vertices of indegree `1` and outdegree `0`; and every
other vertex has indegree `1` or outdegree `1` but not both.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def IsNetwork (N : NetworkData V X) : Prop :=
  (∀ a ∈ N.arcs, a.1 ∈ N.verts ∧ a.2 ∈ N.verts) ∧
    (∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ N.arcs) v v) ∧
    N.root ∈ N.verts ∧ N.indeg N.root = 0 ∧ N.outdeg N.root = 1 ∧
    (∀ v ∈ N.verts, N.indeg v = 0 → v = N.root) ∧
    Set.InjOn N.leaf N.taxa ∧
    N.taxa.image N.leaf = N.verts.filter (fun v => N.indeg v = 1 ∧ N.outdeg v = 0) ∧
    ∀ v ∈ N.verts, v ≠ N.root → v ∉ N.taxa.image N.leaf →
      (N.indeg v = 1 ∧ N.outdeg v ≠ 1 ∨ N.outdeg v = 1 ∧ N.indeg v ≠ 1)

/-- **Reticulation** of the network: a vertex of indegree at least `2`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def IsReticulation (N : NetworkData V X) (v : V) : Prop :=
  v ∈ N.verts ∧ 2 ≤ N.indeg v

/-- **Tree vertex**: a vertex other than the root of indegree `1` and positive outdegree.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def IsTreeVertex (N : NetworkData V X) (v : V) : Prop :=
  v ∈ N.verts ∧ v ≠ N.root ∧ N.indeg v = 1 ∧ N.outdeg v ≠ 0

/-- **Reticulation number**: the number of reticulation arcs minus the number of reticulations,
`∑ (indeg v - 1)` over the reticulations `v`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def reticulationNumber (N : NetworkData V X) : ℕ :=
  ∑ v ∈ N.verts.filter (fun v => 2 ≤ N.indeg v), (N.indeg v - 1)

/-- **Binary network**: every vertex has total degree at most `3`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def IsBinary (N : NetworkData V X) : Prop :=
  ∀ v ∈ N.verts, N.indeg v + N.outdeg v ≤ 3

/-- **Semi-binary network**: every tree vertex has total degree at most `3`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def IsSemiBinary (N : NetworkData V X) : Prop :=
  ∀ v, N.IsTreeVertex v → N.indeg v + N.outdeg v ≤ 3

/-! ### The bulged version and cherry covers -/

/-- **Multiplicity of an arc in the bulged version**: `k - 1` for the outgoing arc of a vertex of
indegree `k ≥ 2` (a reticulation), and `1` otherwise.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 2. -/
def bulgeMult (N : NetworkData V X) (a : V × V) : ℕ :=
  if 2 ≤ N.indeg a.1 then N.indeg a.1 - 1 else 1

/-- **Edges of the bulged version** `B(N)`: `bulgeMult a` parallel copies of each arc `a`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 2. -/
abbrev BEdge (N : NetworkData V X) : Type _ :=
  Σ a : N.arcs, Fin (N.bulgeMult a.1)

/-- The tail of an edge of the bulged version.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 2. -/
def BEdge.src {N : NetworkData V X} (e : N.BEdge) : V := e.1.1.1

/-- The head of an edge of the bulged version.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 2. -/
def BEdge.tgt {N : NetworkData V X} (e : N.BEdge) : V := e.1.1.2

end NetworkData

/-- **Shapes** on a set of edges: a cherry shape `{p → x, p → y}`, given by its two edges, or a
reticulated cherry shape `{pₓ → x, p_y → pₓ, p_y → y}`, given by its edge into `x`, its middle edge
and its free edge.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
inductive Shape (E : Type*) where
  /-- A cherry shape with edges `e₁` and `e₂`. -/
  | cherry (e₁ e₂ : E)
  /-- A reticulated cherry shape with edges `ex`, `emid` (middle) and `ey` (free). -/
  | reticulated (ex emid ey : E)
  deriving DecidableEq

namespace Shape

variable {E : Type*} [DecidableEq E]

/-- The edges of a shape.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def edges : Shape E → Finset E
  | .cherry e₁ e₂ => {e₁, e₂}
  | .reticulated ex emid ey => {ex, emid, ey}

/-- The middle edge of a reticulated cherry shape; a cherry shape has none.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def middle : Shape E → Option E
  | .cherry _ _ => none
  | .reticulated _ emid _ => some emid

/-- Whether a shape is a cherry shape.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def IsCherry : Shape E → Prop
  | .cherry _ _ => True
  | .reticulated _ _ _ => False

instance : DecidablePred (IsCherry : Shape E → Prop) := fun A => by
  cases A <;> unfold IsCherry <;> infer_instance

end Shape

namespace NetworkData

variable {V X : Type*} [DecidableEq V] [DecidableEq X]

/-- The endpoints `x` and `y` of a shape of the bulged version.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def endpoints (N : NetworkData V X) : Shape N.BEdge → Finset V
  | .cherry e₁ e₂ => {e₁.tgt, e₂.tgt}
  | .reticulated ex _ ey => {ex.tgt, ey.tgt}

/-- The internal vertices of a shape of the bulged version: `p` for a cherry shape, `pₓ` and
`p_y` for a reticulated cherry shape.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def internal (N : NetworkData V X) : Shape N.BEdge → Finset V
  | .cherry e₁ _ => {e₁.src}
  | .reticulated ex _ ey => {ex.src, ey.src}

/-- **Valid shape of the bulged version** (Section 2.1). A cherry shape has two edges out of one
vertex `p` into distinct vertices `x` and `y`, the three vertices being distinct. A reticulated
cherry shape has edges `pₓ → x`, `p_y → pₓ` and `p_y → y` on four distinct vertices, `pₓ` being a
reticulation of the network.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def IsShape (N : NetworkData V X) : Shape N.BEdge → Prop
  | .cherry e₁ e₂ => e₁.src = e₂.src ∧ [e₁.src, e₁.tgt, e₂.tgt].Nodup
  | .reticulated ex emid ey =>
      emid.tgt = ex.src ∧ emid.src = ey.src ∧ N.IsReticulation ex.src ∧
        [ex.tgt, ey.tgt, ex.src, ey.src].Nodup

/-- The number of shapes of `P` that contain the edge `e`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def coverCount (N : NetworkData V X) (P : Finset (Shape N.BEdge)) (e : N.BEdge) : ℕ :=
  (P.filter fun A => e ∈ A.edges).card

/-- **Cherry cover of the bulged version** (Definition 4). A set `P` of valid shapes of `B(N)`
such that every edge other than the root edge is covered by some shape, every outgoing edge of a
reticulation is covered exactly once, and the middle edge of every reticulated cherry shape of `P`
is covered exactly once.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 4. -/
def IsCherryCover (N : NetworkData V X) (P : Finset (Shape N.BEdge)) : Prop :=
  (∀ A ∈ P, N.IsShape A) ∧
    (∀ e : N.BEdge, e.src ≠ N.root → 0 < N.coverCount P e) ∧
    (∀ e : N.BEdge, N.IsReticulation e.src → N.coverCount P e = 1) ∧
    ∀ A ∈ P, ∀ m ∈ A.middle, N.coverCount P m = 1

/-- **Cherry decomposition** (Definition 1). A set `P` of valid shapes of `B(N)` covering every edge
other than the root edge exactly once.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definitions 1 and 3. -/
def IsCherryDecomposition (N : NetworkData V X) (P : Finset (Shape N.BEdge)) : Prop :=
  (∀ A ∈ P, N.IsShape A) ∧ ∀ e : N.BEdge, e.src ≠ N.root → N.coverCount P e = 1

/-- **Directly above** (Definition 5): an internal vertex of `B` is an endpoint of `A`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 5. -/
def DirectlyAbove (N : NetworkData V X) (A B : Shape N.BEdge) : Prop :=
  ∃ v ∈ N.internal B, v ∈ N.endpoints A

/-- **Acyclic set of shapes** (Definition 5): no shape of `P` is above itself, where *above* is the
transitive closure of *directly above* among the shapes of `P`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 5. -/
def IsAcyclic (N : NetworkData V X) (P : Finset (Shape N.BEdge)) : Prop :=
  ∀ A ∈ P, ¬ Relation.TransGen (fun A B => A ∈ P ∧ B ∈ P ∧ N.DirectlyAbove A B) A A

/-! ### Tree-based networks -/

/-- The number of arcs out of `v` that are not in `L`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 7. -/
def supportOutdeg (N : NetworkData V X) (L : Finset (V × V)) (v : V) : ℕ :=
  ((N.arcs \ L).filter fun a => a.1 = v).card

/-- **Linking arcs of a base tree** (Definition 7). A set `L` of arcs splits the arcs of `N` into
linking arcs `L` and support arcs such that: every vertex other than the root has exactly one
incoming support arc (the support arcs form a spanning tree from the root); every linking arc ends
at an attachment point, a non-root vertex with exactly one outgoing support arc, and starts at an
attachment point or at a tree vertex of the base tree, a non-root vertex with at least two
outgoing support arcs; every attachment point is incident to a linking arc; and every vertex
without outgoing support arcs is a leaf.

These are the networks obtained from a base tree by Definition 7: subdividing edges of the base
tree by attachment points (the support arcs, whose suppression is the base tree), adding linking
arcs between attachment points and from tree vertices to attachment points, and suppressing the
attachment points without linking arcs. That attachment points have indegree or outdegree `1`,
that the result is acyclic and that it has no parallel arcs are part of `IsNetwork`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 7. -/
def IsLinkingArcs (N : NetworkData V X) (L : Finset (V × V)) : Prop :=
  L ⊆ N.arcs ∧
    (∀ v ∈ N.verts, v ≠ N.root → ((N.arcs \ L).filter fun a => a.2 = v).card = 1) ∧
    (∀ a ∈ L, (a.2 ≠ N.root ∧ N.supportOutdeg L a.2 = 1) ∧
      a.1 ≠ N.root ∧ 1 ≤ N.supportOutdeg L a.1) ∧
    (∀ v ∈ N.verts, v ≠ N.root → N.supportOutdeg L v = 1 → ∃ a ∈ L, a.1 = v ∨ a.2 = v) ∧
    ∀ v ∈ N.verts, N.supportOutdeg L v = 0 → v ∈ N.taxa.image N.leaf

/-- **Tree-based network** (Definition 7): `N` is obtained from some base tree, that is, it has a
set of linking arcs.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 7. -/
def IsTreeBased (N : NetworkData V X) : Prop :=
  ∃ L, N.IsLinkingArcs L

/-! ### Orchard networks -/

/-- **Cherry** `(x, y)` with common parent `p`: distinct taxa whose leaves are both children of `p`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.3. -/
def IsCherryPair (N : NetworkData V X) (x y : X) (p : V) : Prop :=
  x ∈ N.taxa ∧ y ∈ N.taxa ∧ x ≠ y ∧ (p, N.leaf x) ∈ N.arcs ∧ (p, N.leaf y) ∈ N.arcs

/-- **Reticulated cherry** `(x, y)`: distinct taxa such that the parent `pₓ` of the leaf of `x` is a
reticulation, and `pₓ` and the leaf of `y` are children of one vertex `p_y`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.3. -/
def IsReticulatedCherryPair (N : NetworkData V X) (x y : X) (px py : V) : Prop :=
  x ∈ N.taxa ∧ y ∈ N.taxa ∧ x ≠ y ∧ (px, N.leaf x) ∈ N.arcs ∧ (py, px) ∈ N.arcs ∧
    (py, N.leaf y) ∈ N.arcs ∧ N.IsReticulation px

/-- **Reducing the cherry** `(x, y)` with parent `p` (Definition 6, Observation 2). If `p` has
exactly two children, the leaves of `x` and `y` and their arcs are deleted and `p` becomes the leaf
of `y`; otherwise the leaf of `x` and its arc are deleted. The taxon `x` is removed.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 6, Section 2.3 and Observation 2. -/
def reduceCherry (N : NetworkData V X) (x y : X) (p : V) : NetworkData V X :=
  if N.outdeg p = 2 then
    { verts := (N.verts.erase (N.leaf x)).erase (N.leaf y)
      arcs := (N.arcs.erase (p, N.leaf x)).erase (p, N.leaf y)
      root := N.root
      taxa := N.taxa.erase x
      leaf := Function.update N.leaf y p }
  else
    { verts := N.verts.erase (N.leaf x)
      arcs := N.arcs.erase (p, N.leaf x)
      root := N.root
      taxa := N.taxa.erase x
      leaf := N.leaf }

/-- **Reducing the reticulated cherry** `(x, y)` with parents `pₓ` and `p_y` (Definition 6,
Observation 2). The arc `p_y → pₓ` is deleted. If `pₓ` had indegree `2`, the leaf of `x` and its
arc are deleted and `pₓ` becomes the leaf of `x`. If `p_y` had exactly two children, the leaf of `y`
and its arc are deleted and `p_y` becomes the leaf of `y`. No taxon is removed.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 6, Section 2.3 and Observation 2. -/
def reduceReticulatedCherry (N : NetworkData V X) (x y : X) (px py : V) : NetworkData V X :=
  let verts₁ := if N.indeg px = 2 then N.verts.erase (N.leaf x) else N.verts
  let arcs₁ := if N.indeg px = 2 then (N.arcs.erase (py, px)).erase (px, N.leaf x)
    else N.arcs.erase (py, px)
  let leaf₁ := if N.indeg px = 2 then Function.update N.leaf x px else N.leaf
  if N.outdeg py = 2 then
    { verts := verts₁.erase (N.leaf y)
      arcs := arcs₁.erase (py, N.leaf y)
      root := N.root
      taxa := N.taxa
      leaf := Function.update leaf₁ y py }
  else
    { verts := verts₁
      arcs := arcs₁
      root := N.root
      taxa := N.taxa
      leaf := leaf₁ }

/-- **One reduction step**: `N'` is obtained from `N` by reducing a cherry or a reticulated cherry.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.3. -/
def Reduces (N N' : NetworkData V X) : Prop :=
  (∃ x y p, N.IsCherryPair x y p ∧ N' = N.reduceCherry x y p) ∨
    ∃ x y px py, N.IsReticulatedCherryPair x y px py ∧ N' = N.reduceReticulatedCherry x y px py

/-- **The single-leaf network**: one taxon, whose leaf is the only child of the root.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 8 and proof of Theorem 2. -/
def IsSingleLeaf (N : NetworkData V X) : Prop :=
  ∃ x, N.taxa = {x} ∧ N.verts = {N.root, N.leaf x} ∧ N.arcs = {(N.root, N.leaf x)}

/-- **Orchard network** (Definition 8): a sequence of reductions of cherries and reticulated
cherries turns `N` into the single-leaf network.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 8. -/
def IsOrchard (N : NetworkData V X) : Prop :=
  ∃ N', Relation.ReflTransGen Reduces N N' ∧ N'.IsSingleLeaf

/-! ### Resolutions -/

/-- **`N` is obtained from `M` by contracting arcs.** For some set `C` of arcs of `M` and some map
`φ` of vertices: `φ` maps the vertices of `M` onto those of `N`, two vertices of `M` have the same
image exactly when they are joined by a path of arcs of `C` (in either direction), `φ` maps the
other arcs of `M` bijectively onto the arcs of `N`, and `φ` preserves the root, the taxa and their
leaves.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def ContractsTo (M : NetworkData ℕ X) (N : NetworkData V X) : Prop :=
  ∃ (φ : ℕ → V) (C : Finset (ℕ × ℕ)), C ⊆ M.arcs ∧ M.verts.image φ = N.verts ∧
    (∀ u ∈ M.verts, ∀ w ∈ M.verts,
      φ u = φ w ↔ Relation.ReflTransGen (fun a b => (a, b) ∈ C ∨ (b, a) ∈ C) u w) ∧
    Set.BijOn (fun a : ℕ × ℕ => (φ a.1, φ a.2)) ↑(M.arcs \ C) ↑N.arcs ∧
    φ M.root = N.root ∧ M.taxa = N.taxa ∧ ∀ x ∈ N.taxa, φ (M.leaf x) = N.leaf x

/-! ### Results -/

/-- **Counting lemma** (Lemma 1). In a binary network with `n` taxa and reticulation number `r`,
every cherry decomposition has exactly `n - 1` cherry shapes and `r` reticulated cherry shapes.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Lemma 1. -/
theorem_wanted card_cherryShapes_of_isCherryDecomposition {N : NetworkData V X}
    (hN : N.IsNetwork) (hb : N.IsBinary) {P : Finset (Shape N.BEdge)}
    (hP : N.IsCherryDecomposition P) :
    (P.filter Shape.IsCherry).card = N.taxa.card - 1 ∧
      (P.filter fun A => ¬ A.IsCherry).card = N.reticulationNumber

/-- **Covers of binary networks are decompositions** (Lemma 3). For a binary network, a set of
shapes of the bulged version is a cherry cover iff it is a cherry decomposition.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definitions 1 and 4 and Lemma 3. -/
theorem_wanted isCherryCover_iff_isCherryDecomposition {N : NetworkData V X}
    (hN : N.IsNetwork) (hb : N.IsBinary) (P : Finset (Shape N.BEdge)) :
    N.IsCherryCover P ↔ N.IsCherryDecomposition P

/-- **Cherry covers by cherry shapes** (Lemma 4). The bulged version of a network has a cherry cover
consisting of cherry shapes only iff the network has no reticulation, that is, is a tree.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Lemma 4. -/
theorem_wanted exists_isCherryCover_cherry_iff {N : NetworkData V X} (hN : N.IsNetwork) :
    (∃ P, N.IsCherryCover P ∧ ∀ A ∈ P, A.IsCherry) ↔ ∀ v, ¬ N.IsReticulation v

/-- **Tree-based networks** (Theorem 1). A network is tree-based iff its bulged version has a
cherry cover.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Theorem 1. -/
theorem_wanted isTreeBased_iff_exists_isCherryCover {N : NetworkData V X} (hN : N.IsNetwork) :
    N.IsTreeBased ↔ ∃ P, N.IsCherryCover P

/-- **Orchard networks** (Theorem 2). A network is orchard iff its bulged version has an acyclic
cherry cover.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Theorem 2. -/
theorem_wanted isOrchard_iff_exists_isCherryCover {N : NetworkData V X} (hN : N.IsNetwork) :
    N.IsOrchard ↔ ∃ P, N.IsCherryCover P ∧ N.IsAcyclic P

/-- **Orchard networks are tree-based** (Corollary 2).

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Corollary 2. -/
theorem_wanted isTreeBased_of_isOrchard {N : NetworkData V X} (hN : N.IsNetwork)
    (h : N.IsOrchard) : N.IsTreeBased

/-- **Tree-basedness and resolutions** (Lemma 5). A network is tree-based iff some binary
resolution of it is tree-based, and iff some semi-binary resolution of it is tree-based; a
resolution is a binary (resp. semi-binary) network that contracts onto it.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Lemma 5. -/
theorem_wanted isTreeBased_iff_exists_resolution {N : NetworkData V X} (hN : N.IsNetwork) :
    (N.IsTreeBased ↔
      ∃ M : NetworkData ℕ X, M.IsNetwork ∧ M.IsBinary ∧ M.ContractsTo N ∧ M.IsTreeBased) ∧
    (N.IsTreeBased ↔
      ∃ M : NetworkData ℕ X, M.IsNetwork ∧ M.IsSemiBinary ∧ M.ContractsTo N ∧ M.IsTreeBased)

/-- **Orchard networks and resolutions** (Lemma 7). A network is orchard iff some binary resolution
of it is orchard, and iff some semi-binary resolution of it is orchard.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Lemma 7. -/
theorem_wanted isOrchard_iff_exists_resolution {N : NetworkData V X} (hN : N.IsNetwork) :
    (N.IsOrchard ↔
      ∃ M : NetworkData ℕ X, M.IsNetwork ∧ M.IsBinary ∧ M.ContractsTo N ∧ M.IsOrchard) ∧
    (N.IsOrchard ↔
      ∃ M : NetworkData ℕ X, M.IsNetwork ∧ M.IsSemiBinary ∧ M.ContractsTo N ∧ M.IsOrchard)

end NetworkData

end WantedExt.Biology.CherryCoverNetworksWanted
