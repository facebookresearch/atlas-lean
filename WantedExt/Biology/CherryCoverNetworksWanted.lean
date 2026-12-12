/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.OrchardNetworksWanted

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

Networks, their reticulations, binary networks, the reticulation number and orchard networks are
those of `WantedExt.Biology.OrchardNetworksWanted`, whose reduction of a cherry or a reticulated
cherry followed by suppression of vertices of indegree `1` and outdegree `1` is the source's
reduction (its Observation 2), and whose terminal network is the single-leaf tree. Resolutions of a
network are networks on a vertex type `Fin m` that contract onto it.

Two readings differ from the source as printed. A *reticulation* is always a reticulation of the
network: the source also calls a vertex of the bulged version a reticulation when it has indegree
at least `2` there, which would include a tree vertex below a reticulation of indegree at least
`3`, and then the characterization of tree-based networks fails. And the source's "network on a
single leaf" that orchard networks reduce to is the single-leaf tree (the base case of its proof of
Theorem 2): a network with one leaf can contain reticulations, and such a network can have no
acyclic cherry cover.
-/

namespace WantedExt.Biology.CherryCoverNetworksWanted

open Finset WantedExt.Biology.OrchardNetworksWanted

variable {V X : Type*} [Fintype V] [DecidableEq V]

/-! ### The bulged version and cherry covers -/

/-- **Multiplicity of an arc in the bulged version**: `k - 1` for an arc out of a vertex of
indegree `k ≥ 2` (a reticulation), and `1` otherwise.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 2. -/
noncomputable def bulgeMult (N : NetworkData V X) (a : V × V) : ℕ :=
  if 2 ≤ indegree N a.1 then indegree N a.1 - 1 else 1

/-- **Edges of the bulged version** `B(N)`: `bulgeMult a` parallel copies of each arc `a`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 2. -/
abbrev BEdge (N : NetworkData V X) : Type _ :=
  Σ a : {a : V × V // N.graph.Adj a.1 a.2}, Fin (bulgeMult N a.1)

/-- The tail of an edge of the bulged version.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 2. -/
def BEdge.src {N : NetworkData V X} (e : BEdge N) : V := e.1.1.1

/-- The head of an edge of the bulged version.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 2. -/
def BEdge.tgt {N : NetworkData V X} (e : BEdge N) : V := e.1.1.2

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

/-- The endpoints `x` and `y` of a shape of the bulged version.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def endpoints (N : NetworkData V X) : Shape (BEdge N) → Finset V
  | .cherry e₁ e₂ => {e₁.tgt, e₂.tgt}
  | .reticulated ex _ ey => {ex.tgt, ey.tgt}

/-- The internal vertices of a shape of the bulged version: `p` for a cherry shape, `pₓ` and
`p_y` for a reticulated cherry shape.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def internal (N : NetworkData V X) : Shape (BEdge N) → Finset V
  | .cherry e₁ _ => {e₁.src}
  | .reticulated ex _ ey => {ex.src, ey.src}

/-- **Valid shape of the bulged version** (Section 2.1). A cherry shape has two edges out of one
vertex `p` into distinct vertices `x` and `y`, the three vertices being distinct. A reticulated
cherry shape has edges `pₓ → x`, `p_y → pₓ` and `p_y → y` on four distinct vertices, `pₓ` being a
reticulation of the network.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
def IsShape (N : NetworkData V X) : Shape (BEdge N) → Prop
  | .cherry e₁ e₂ => e₁.src = e₂.src ∧ [e₁.src, e₁.tgt, e₂.tgt].Nodup
  | .reticulated ex emid ey =>
      emid.tgt = ex.src ∧ emid.src = ey.src ∧ IsReticulation N ex.src ∧
        [ex.tgt, ey.tgt, ex.src, ey.src].Nodup

/-- The number of shapes of `P` that contain the edge `e`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2.1. -/
noncomputable def coverCount {N : NetworkData V X} (P : Finset (Shape (BEdge N)))
    (e : BEdge N) : ℕ :=
  (P.filter fun A => e ∈ A.edges).card

/-- **Cherry cover of the bulged version** (Definition 4). A set `P` of valid shapes of `B(N)`
such that every edge other than the root edge is covered by some shape, every outgoing edge of a
reticulation is covered exactly once, and the middle edge of every reticulated cherry shape of `P`
is covered exactly once.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 4. -/
def IsCherryCover (N : NetworkData V X) (P : Finset (Shape (BEdge N))) : Prop :=
  (∀ A ∈ P, IsShape N A) ∧
    (∀ e : BEdge N, e.src ≠ N.root → 0 < coverCount P e) ∧
    (∀ e : BEdge N, IsReticulation N e.src → coverCount P e = 1) ∧
    ∀ A ∈ P, ∀ m ∈ A.middle, coverCount P m = 1

/-- **Cherry decomposition** (Definition 1). A set `P` of valid shapes of `B(N)` covering every edge
other than the root edge exactly once.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definitions 1 and 3. -/
def IsCherryDecomposition (N : NetworkData V X) (P : Finset (Shape (BEdge N))) : Prop :=
  (∀ A ∈ P, IsShape N A) ∧ ∀ e : BEdge N, e.src ≠ N.root → coverCount P e = 1

/-- **Directly above** (Definition 5): an internal vertex of `B` is an endpoint of `A`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 5. -/
def DirectlyAbove (N : NetworkData V X) (A B : Shape (BEdge N)) : Prop :=
  ∃ v ∈ internal N B, v ∈ endpoints N A

/-- **Acyclic set of shapes** (Definition 5): no shape of `P` is above itself, where *above* is the
transitive closure of *directly above* among the shapes of `P`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 5. -/
def IsAcyclic (N : NetworkData V X) (P : Finset (Shape (BEdge N))) : Prop :=
  ∀ A ∈ P, ¬ Relation.TransGen (fun A B => A ∈ P ∧ B ∈ P ∧ DirectlyAbove N A B) A A

/-! ### Tree-based networks -/

/-- The number of arcs out of `v` that are not in `L`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 7. -/
noncomputable def supportOutdeg (N : NetworkData V X) (L : Finset (V × V)) (v : V) : ℕ := by
  classical
  exact (univ.filter fun w => N.graph.Adj v w ∧ (v, w) ∉ L).card

/-- The number of arcs into `v` that are not in `L`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 7. -/
noncomputable def supportIndeg (N : NetworkData V X) (L : Finset (V × V)) (v : V) : ℕ := by
  classical
  exact (univ.filter fun u => N.graph.Adj u v ∧ (u, v) ∉ L).card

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
  (∀ a ∈ L, N.graph.Adj a.1 a.2) ∧
    (∀ v ∈ N.vertices, v ≠ N.root → supportIndeg N L v = 1) ∧
    (∀ a ∈ L, (a.2 ≠ N.root ∧ supportOutdeg N L a.2 = 1) ∧
      a.1 ≠ N.root ∧ 1 ≤ supportOutdeg N L a.1) ∧
    (∀ v ∈ N.vertices, v ≠ N.root → supportOutdeg N L v = 1 → ∃ a ∈ L, a.1 = v ∨ a.2 = v) ∧
    ∀ v ∈ N.vertices, supportOutdeg N L v = 0 → IsLeaf N v

/-- **Tree-based network** (Definition 7): `N` is obtained from some base tree, that is, it has a
set of linking arcs.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definition 7. -/
def IsTreeBased (N : NetworkData V X) : Prop :=
  ∃ L, IsLinkingArcs N L

/-! ### Resolutions -/

/-- **`N` is obtained from `M` by contracting arcs.** For some set `C` of arcs of `M` and some map
`φ` of vertices: `φ` maps the vertices of `M` onto those of `N`, two vertices of `M` have the same
image exactly when they are joined by a path of arcs of `C` (in either direction), `φ` maps the
other arcs of `M` bijectively onto the arcs of `N`, and `φ` preserves the root, the taxa and the
labels of the leaves.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def ContractsTo {m : ℕ} (M : NetworkData (Fin m) X) (N : NetworkData V X) : Prop :=
  ∃ (φ : Fin m → V) (C : Finset (Fin m × Fin m)), (∀ a ∈ C, M.graph.Adj a.1 a.2) ∧
    M.vertices.image φ = N.vertices ∧
    (∀ u ∈ M.vertices, ∀ w ∈ M.vertices,
      φ u = φ w ↔ Relation.ReflTransGen (fun a b => (a, b) ∈ C ∨ (b, a) ∈ C) u w) ∧
    Set.BijOn (fun a : Fin m × Fin m => (φ a.1, φ a.2)) {a | M.graph.Adj a.1 a.2 ∧ a ∉ C}
      {a | N.graph.Adj a.1 a.2} ∧
    φ M.root = N.root ∧ M.taxa = N.taxa ∧
    ∀ v ∈ M.vertices, ∀ x, M.label v = some x → N.label (φ v) = some x

/-- **Semi-binary network**: every tree vertex has total degree `3`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Section 2. -/
def IsSemiBinary (N : NetworkData V X) : Prop :=
  IsNetwork N ∧ ∀ v, IsTreeNode N v → indegree N v + outdegree N v = 3

/-! ### Results -/

/-- **Counting lemma** (Lemma 1). In a binary network with `n` taxa and reticulation number `r`,
every cherry decomposition has exactly `n - 1` cherry shapes and `r` reticulated cherry shapes.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Lemma 1. -/
theorem_wanted card_cherryShapes_of_isCherryDecomposition {N : NetworkData V X}
    (hb : IsBinary N) {P : Finset (Shape (BEdge N))} (hP : IsCherryDecomposition N P) :
    (P.filter Shape.IsCherry).card = N.taxa.card - 1 ∧
      (P.filter fun A => ¬ A.IsCherry).card = reticulationNumber N

/-- **Covers of binary networks are decompositions** (the consequence of Lemma 3 drawn after it,
p. 4). For a binary network, a set of shapes of the bulged version is a cherry cover iff it is a
cherry decomposition.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Definitions 1 and 4, Lemma 3 and the remark after it. -/
theorem_wanted isCherryCover_iff_isCherryDecomposition {N : NetworkData V X}
    (hb : IsBinary N) (P : Finset (Shape (BEdge N))) :
    IsCherryCover N P ↔ IsCherryDecomposition N P

/-- **Cherry covers by cherry shapes** (Lemma 4). The bulged version of a network has a cherry cover
consisting of cherry shapes only iff the network has no reticulation, that is, is a tree.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Lemma 4. -/
theorem_wanted exists_isCherryCover_cherry_iff {N : NetworkData V X} (hN : IsNetwork N) :
    (∃ P, IsCherryCover N P ∧ ∀ A ∈ P, A.IsCherry) ↔ ∀ v, ¬ IsReticulation N v

/-- **Tree-based networks** (Theorem 1). A network is tree-based iff its bulged version has a
cherry cover.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Theorem 1. -/
theorem_wanted isTreeBased_iff_exists_isCherryCover {N : NetworkData V X} (hN : IsNetwork N) :
    IsTreeBased N ↔ ∃ P, IsCherryCover N P

/-- **Orchard networks** (Theorem 2). A network is orchard iff its bulged version has an acyclic
cherry cover.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Theorem 2. -/
theorem_wanted isOrchard_iff_exists_isCherryCover {N : NetworkData V X} (hN : IsNetwork N) :
    IsOrchard N ↔ ∃ P, IsCherryCover N P ∧ IsAcyclic N P

/-- **Orchard networks are tree-based** (Corollary 2).

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Corollary 2. -/
theorem_wanted isTreeBased_of_isOrchard {N : NetworkData V X} (h : IsOrchard N) :
    IsTreeBased N

/-- **Tree-basedness and resolutions** (Lemma 5). A network is tree-based iff some binary
resolution of it is tree-based, and iff some semi-binary resolution of it is tree-based; a
resolution is a binary (resp. semi-binary) network that contracts onto it.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Lemma 5. -/
theorem_wanted isTreeBased_iff_exists_resolution {N : NetworkData V X} (hN : IsNetwork N) :
    (IsTreeBased N ↔
      ∃ m, ∃ M : NetworkData (Fin m) X, IsBinary M ∧ ContractsTo M N ∧ IsTreeBased M) ∧
    (IsTreeBased N ↔
      ∃ m, ∃ M : NetworkData (Fin m) X, IsSemiBinary M ∧ ContractsTo M N ∧ IsTreeBased M)

/-- **Orchard networks and resolutions** (Lemma 7). A network is orchard iff some binary resolution
of it is orchard, and iff some semi-binary resolution of it is orchard.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, *A unifying
characterization of tree-based networks and orchard networks using cherry covers*,
arXiv:2004.07677 (2020), Lemma 7. -/
theorem_wanted isOrchard_iff_exists_resolution {N : NetworkData V X} (hN : IsNetwork N) :
    (IsOrchard N ↔
      ∃ m, ∃ M : NetworkData (Fin m) X, IsBinary M ∧ ContractsTo M N ∧ IsOrchard M) ∧
    (IsOrchard N ↔
      ∃ m, ∃ M : NetworkData (Fin m) X, IsSemiBinary M ∧ ContractsTo M N ∧ IsOrchard M)

end WantedExt.Biology.CherryCoverNetworksWanted
