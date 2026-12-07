/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Basic
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition

/-!
# TREEWIDTH: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.TreewidthWanted` use, moved
here so that their proofs can import them.

INSTANCE: a graph `G = (V, E)` and an integer `K`. QUESTION: is the treewidth of `G` at most
`K`?

Following Bodlaender et al. (Section 2): a tree decomposition of `G` is a pair `(T, β)` such
that `T` is a tree and `β` assigns each node `x` of `T` a bag `β(x) ⊆ V(G)`, satisfying: every
vertex of `G` belongs to some bag, for every edge of `G` there exists a bag containing both
endpoints of the edge, and for every vertex `v` of `G` the set of nodes `x` of `T` such that
`v ∈ β(x)` induces a connected subtree of `T`. The width of `(T, β)` is the maximum over the
nodes `x` of `|β(x)| - 1`, and the treewidth `tw(G)` is the minimum width of a tree
decomposition of `G`. So `tw(G) ≤ K` exactly when some tree decomposition has all bags of size
at most `K + 1`. Arnborg, Corneil and Proskurowski state the problem for partial `k`-trees
(subgraphs of `k`-trees), the graphs of treewidth at most `k`.

The graph is given by an edge list on `Fin n`. The tree is a Mathlib `SimpleGraph` on `Fin N`
nodes for some `N` (`SimpleGraph.IsTree`), the bags are `Finset`s of vertices, and "induces a
connected subtree" is Mathlib's `Connected` for the subgraph of `T` induced on
`{x | v ∈ β x}`. `K` ranges over `ℕ` (Bodlaender et al.: "an integer `k`"; a negative `k`
admits only the graph with no vertices, at `k = -1`). Isolated vertices do not
change the answer (each can be put in a new one-vertex bag attached to any node), so the binary
vertex count does not make the problem succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree",
SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024;
H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, "Treewidth is NP-complete on cubic graphs (and related results)", arXiv:2301.10031
(Section 2: the definitions of tree decompositions, width and treewidth used below, the decision
problem TREEWIDTH, and the attribution of its NP-completeness to Arnborg, Corneil and
Proskurowski; journal version: Electronic Journal of Combinatorics 32(3) (2025), #P3.36,
doi:10.37236/13205).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Treewidth

/-- An instance: vertex count `n` (vertices `0, …, n - 1`), edge list, bound `K`. -/
abbrev TreewidthInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : TreewidthInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `0, …, n - 1` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : TreewidthInstance) : Prop :=
  i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

/-- `(T, β)` is a tree decomposition of the finite graph `G`: `T` is a tree, every vertex of `G`
belongs to some bag, for every edge of `G` some bag contains both endpoints, and for every vertex
`v` of `G` the nodes whose bags contain `v` induce a connected subgraph of `T`. -/
def IsTreeDecomposition {V : Type*} [Finite V] (G : SimpleGraph V) {N : ℕ} (T : SimpleGraph (Fin N))
    (β : Fin N → Finset V) : Prop :=
  T.IsTree ∧ (∀ v, ∃ x, v ∈ β x) ∧ (∀ u v, G.Adj u v → ∃ x, u ∈ β x ∧ v ∈ β x) ∧
    ∀ v, (T.induce {x | v ∈ β x}).Connected

/-- The finite graph `G` has treewidth at most `K`: some tree decomposition of `G` has width at
most `K`, i.e. all its bags have at most `K + 1` vertices. -/
def TreewidthAtMost {V : Type*} [Finite V] (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∃ (N : ℕ) (T : SimpleGraph (Fin N)) (β : Fin N → Finset V),
    IsTreeDecomposition G T β ∧ ∀ x, (β x).card ≤ K + 1

/-- The graph of the instance has treewidth at most `K`. -/
def TreewidthFeasible (i : TreewidthInstance) : Prop :=
  TreewidthAtMost (Graph i) i.2.2

/-- If a graph on a finite vertex type has treewidth at most `K` in the sense of
`TreewidthAtMost`, it has treewidth at most `K` in the sense of
`SimpleGraph.HasTreewidthAtMost`. Derived here. -/
theorem hasTreewidthAtMost_of_treewidthAtMost {V : Type} [Finite V] {G : SimpleGraph V}
    {K : ℕ} (h : TreewidthAtMost G K) : G.HasTreewidthAtMost K := by
  -- The bags carry over unchanged; connected occurrence subtrees give the coherence condition
  -- (T3), since a tree has one path between two nodes.
  obtain ⟨N, T, β, ⟨hT, hcov, hedge, hconn⟩, hcard⟩ := h
  refine ⟨{
      ι := Fin N
      T := T
      isTree := hT
      bag := fun x => (β x : Set V)
      cover := hcov
      edge_mem := hedge
      coherent := ?_ }, ?_⟩
  · intro t₁ t₃ t₂ p hp ht₂ v hv
    obtain ⟨h₁, h₃⟩ := hv
    obtain ⟨q⟩ := (hconn v).preconnected ⟨t₁, h₁⟩ ⟨t₃, h₃⟩
    let q' := q.map (SimpleGraph.Embedding.induce {x | v ∈ β x}).toHom
    have hsub : ∀ x ∈ q'.support, v ∈ β x := by
      intro x hx
      simp only [q', SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    have hpq : (⟨p, hp⟩ : T.Path t₁ t₃) = ⟨q'.bypass, q'.bypass_isPath⟩ :=
      Subsingleton.elim (h := hT.isAcyclic.subsingleton_path _ _) _ _
    have ht₂' : t₂ ∈ q'.bypass.support := by
      have := congrArg (fun r : T.Path t₁ t₃ => t₂ ∈ (r : T.Walk t₁ t₃).support) hpq
      simpa [ht₂] using this
    exact hsub t₂ (q'.support_bypass_subset_support ht₂')
  · intro x
    simp only [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hcard x

/-- If a graph on a finite vertex type has treewidth at most `K` in the sense of
`SimpleGraph.HasTreewidthAtMost`, it has treewidth at most `K` in the sense of
`TreewidthAtMost`. Derived here. -/
theorem treewidthAtMost_of_hasTreewidthAtMost {V : Type} [Finite V] {G : SimpleGraph V}
    {K : ℕ} (h : G.HasTreewidthAtMost K) : TreewidthAtMost G K := by
  -- Number the finitely many nodes by `Fin N` and turn the bags into finsets; (T3) makes the
  -- nodes whose bags contain a vertex a connected subtree.
  classical
  obtain ⟨D, hD⟩ := h
  have := D.finite
  let e : D.ι ≃ Fin (Nat.card D.ι) := Finite.equivFin D.ι
  let φ : D.T ≃g D.T.map e.toEmbedding := SimpleGraph.Iso.map e D.T
  let β : Fin (Nat.card D.ι) → Finset V := fun x => (D.bag (e.symm x)).toFinite.toFinset
  have hβ : ∀ x v, v ∈ β x ↔ v ∈ D.bag (e.symm x) := fun x v => Set.Finite.mem_toFinset _
  refine ⟨Nat.card D.ι, D.T.map e.toEmbedding, β, ⟨φ.isTree_iff.1 D.isTree, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    obtain ⟨t, ht⟩ := D.cover v
    exact ⟨e t, (hβ _ _).2 (by simpa using ht)⟩
  · intro u v huv
    obtain ⟨t, hu, hv⟩ := D.edge_mem u v huv
    exact ⟨e t, (hβ _ _).2 (by simpa using hu), (hβ _ _).2 (by simpa using hv)⟩
  · intro v
    obtain ⟨t₀, ht₀⟩ := D.cover v
    have hφ : ∀ t, e.symm (φ t) = t := fun t => by simp [φ]
    refine SimpleGraph.induce_connected_of_patches (φ t₀) ((hβ _ _).2 (by rw [hφ]; exact ht₀)) ?_
    intro x hx
    obtain ⟨y, rfl⟩ := φ.surjective x
    have hy : v ∈ D.bag y := by simpa [hβ, hφ] using hx
    obtain ⟨q, hq⟩ := (D.isTree.existsUnique_path t₀ y).exists
    let q' := q.map φ.toHom
    have hsupp : ∀ z ∈ q'.support, v ∈ β z := by
      intro z hz
      simp only [q', SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hw' : v ∈ D.bag w := D.coherent t₀ y w q hq hw ⟨ht₀, hy⟩
      exact (hβ _ _).2 (by rw [show e.symm (φ.toHom w) = w from hφ w]; exact hw')
    exact ⟨{z | z ∈ q'.support}, fun z hz => hsupp z hz, q'.start_mem_support,
      q'.end_mem_support, (q'.connected_induce_support).preconnected _ _⟩
  · intro x
    have h := hD (e.symm x)
    rw [← (D.bag (e.symm x)).toFinite.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h

/-- For a graph on a finite vertex type, `TreewidthAtMost G K` holds exactly when
`G.HasTreewidthAtMost K`. Derived here. -/
theorem treewidthAtMost_iff {V : Type} [Finite V] (G : SimpleGraph V) (K : ℕ) :
    TreewidthAtMost G K ↔ G.HasTreewidthAtMost K :=
  ⟨hasTreewidthAtMost_of_treewidthAtMost, treewidthAtMost_of_hasTreewidthAtMost⟩

/-- An instance `(n, E, K)` of TREEWIDTH is feasible exactly when its graph has treewidth at
most `K` in the sense of `SimpleGraph.HasTreewidthAtMost`. Derived here. -/
theorem treewidthFeasible_iff (i : TreewidthInstance) :
    TreewidthFeasible i ↔ (Graph i).HasTreewidthAtMost i.2.2 :=
  treewidthAtMost_iff _ _

open Classical in
/-- TREEWIDTH as a decision problem over bitstrings. -/
noncomputable def treewidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (WellFormed i ∧ TreewidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.Treewidth
