/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LevelTwoNetworkEnumeration
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import MathlibExt.GraphTheory.BookThicknessOfSubdivisionsDefs
public import Mathlib.Data.Set.Card

/-! # The graph classes counted by the level-two enumeration theorem

Vertex indices are auxiliary. Quotient by all graph isomorphisms preserving the root and the
leaf labels, not by plane embeddings or by arbitrary permutations of the taxon labels. We
use one-page book embeddability for outer planarity. For level two this is equivalent to
terminal planarity (Liu, Lu, Wu and Yu, Proposition 1.1). The separate graph cardinality is
not defined by the generating-function equation.
-/

@[expose] public section

namespace Phylogenetics.LevelTwo

open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted (HasBookEmbedding)

/-- A finite directed graph on numbered vertices, with a root and one designated vertex for
each of the `n` leaf labels. The degree, acyclicity and admissibility tests are separate.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1. -/
structure Presentation (n : ℕ) where
  /-- The number of vertices.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1. -/
  size : ℕ
  /-- The arcs, as a relation without multiplicities.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1. -/
  graph : Digraph (Fin size)
  /-- The marked root.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1. -/
  root : Fin size
  /-- The vertex bearing each label.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1. -/
  leaf : Fin n → Fin size

namespace Presentation

open Classical in
/-- A nontrivial block of a finite simple graph is an inclusion-maximal vertex set inducing a
2-vertex-connected graph: it has more than two vertices, is connected, and remains connected
after any one vertex is deleted.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1, 2-connected components. -/
def IsBlock {k : ℕ} (g : SimpleGraph (Fin k)) (b : Set (Fin k)) : Prop :=
  (g.induce b).IsVertexConnected 2 ∧ ∀ s : Set (Fin k),
    b ⊆ s → (g.induce s).IsVertexConnected 2 → s ⊆ b

/-- For `n` labelled leaves a presentation is admissible if it is acyclic, its root reaches
every vertex, and it is the isolated labelled leaf for `n=1`, or, for `n≥2`, has a planted
root of degrees `(0,1)`, precisely the labelled leaves of degrees `(1,0)`, and all other
vertices of degrees `(1,2)` or `(2,1)`. Each nontrivial block has at most two reticulations
and at least two outgoing cut arcs. The labels are injective and there are no size-zero networks.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1 and the singleton term in Fig. 2. -/
def IsLevelTwo {n : ℕ} (p : Presentation n) : Prop :=
  let g := SimpleGraph.fromRel p.graph.Adj
  let indeg (v : Fin p.size) := {u | p.graph.Adj u v}.ncard
  let outdeg (v : Fin p.size) := {u | p.graph.Adj v u}.ncard
  p.graph.IsAcyclic ∧ (∀ v, Relation.ReflTransGen p.graph.Adj p.root v) ∧
    Function.Injective p.leaf ∧
    ((n = 1 ∧ p.size = 1) ∨ (2 ≤ n ∧ indeg p.root = 0 ∧ outdeg p.root = 1 ∧
      (∀ v, v ∈ Set.range p.leaf ↔ indeg v = 1 ∧ outdeg v = 0) ∧
      ∀ v, v ≠ p.root → v ∉ Set.range p.leaf →
        (indeg v = 1 ∧ outdeg v = 2) ∨ (indeg v = 2 ∧ outdeg v = 1))) ∧
    ∀ b, IsBlock g b → {v ∈ b | indeg v = 2}.ncard ≤ 2 ∧
      2 ≤ {e : Fin p.size × Fin p.size | e.1 ∈ b ∧ e.2 ∉ b ∧ p.graph.Adj e.1 e.2 ∧
        g.IsBridge s(e.1, e.2)}.ncard

/-- Every non-root internal vertex has a child with exactly one parent (a tree node or leaf
in an admissible presentation). The separate one-child planted root is not an interior node.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1. -/
def IsTreeChild {n : ℕ} (p : Presentation n) : Prop :=
  ∀ v, v ≠ p.root → (∃ u, p.graph.Adj v u) →
    ∃ w, p.graph.Adj v w ∧ ∃! u, p.graph.Adj u w

/-- Every reticulation (vertex with exactly two parents) ends a unique tree cycle. A cycle
is an unordered pair of distinct directed simple paths with a common source and that
reticulation as sink, disjoint interiors, and one parent at each interior vertex.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1, citing Gunawan, Rathin and Zhang,
*Counting and enumerating galled networks*, Discrete Appl. Math. 283 (2020), §2. -/
def IsGalled {n : ℕ} (p : Presentation n) : Prop :=
  ∀ v, {u | p.graph.Adj u v}.ncard = 2 → ∃! c : Sym2 (List (Fin p.size)),
    ∃ s : Fin p.size, ∃ a b : List (Fin p.size), s ≠ v ∧ a ≠ b ∧ a.Disjoint b ∧
      (s :: (a ++ [v])) ∈ p.graph.paths ∧ (s :: (b ++ [v])) ∈ p.graph.paths ∧
      (∀ x ∈ a ++ b, ∃! u, p.graph.Adj u x) ∧
      c = s(s :: (a ++ [v]), s :: (b ++ [v]))

/-- The level-two presentations satisfying the structural restriction `f` and, when `outer`
is true, admitting a one-page book embedding of the underlying graph (outer planarity).
No embedding is part of the data being counted.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1, Proposition 1.1; Bernhart and Kainen,
*The book thickness of a graph*, J. Combin. Theory Ser. B 27 (1979), Theorem 1. -/
def InFamily {n : ℕ} (p : Presentation n) (outer : Bool) (f : Family) : Prop :=
  p.IsLevelTwo ∧ (outer = true → HasBookEmbedding (SimpleGraph.fromRel p.graph.Adj) 1) ∧
    match f with
    | .general => True
    | .treeChild => p.IsTreeChild
    | .galled => p.IsGalled
    | .galledTreeChild => p.IsGalled ∧ p.IsTreeChild

/-- Two presentations on `n` leaves are isomorphic if a bijection on their vertex sets
carries root to root, carries each leaf to the leaf with the same label, and preserves and
reflects all arcs.
Sources: Bouvel, Gambette and Mansouri, arXiv:1909.10460v3, §2.1. -/
def Iso {n : ℕ} (p q : Presentation n) : Prop :=
  ∃ e : Fin p.size ≃ Fin q.size, e p.root = q.root ∧
    (∀ i, e (p.leaf i) = q.leaf i) ∧ ∀ a b, p.graph.Adj a b ↔ q.graph.Adj (e a) (e b)

end Presentation

/-- For a structural class `f`, a planarity flag and `n` leaves, the cardinality of the
isomorphism classes of admissible presentations. Isomorphisms preserve the root and all
leaf labels. `Nat.card` uses its usual zero convention on an infinite quotient.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1 and Theorem 2.1. -/
noncomputable def graphCount (outer : Bool) (f : Family) (n : ℕ) : ℕ :=
  Nat.card (Quot (fun p q : {p : Presentation n // p.InFamily outer f} => p.val.Iso q.val))

private abbrev singleLeaf : Presentation 1 := ⟨1, ⟨fun _ _ => False⟩, 0, id⟩

private theorem singleLeaf_mem (outer : Bool) (f : Family) : singleLeaf.InFamily outer f := by
  classical
  have hn : ∀ b : Set (Fin 1),
      ¬ Presentation.IsBlock (SimpleGraph.fromRel singleLeaf.graph.Adj) b := by
    intro b hb
    have hsmall : Fintype.card b ≤ 1 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun x : b => (x : Fin 1)) Subtype.val_injective
    have hlarge : 2 < Fintype.card b := hb.1.card_gt
    omega
  have htc : singleLeaf.IsTreeChild := by intro v _ h; obtain ⟨u, hu⟩ := h; exact hu.elim
  have hg : singleLeaf.IsGalled := by simp [Presentation.IsGalled, singleLeaf]
  refine ⟨⟨?_, ?_, Function.injective_id, Or.inl ⟨rfl, rfl⟩, fun b hb => (hn b hb).elim⟩, ?_, ?_⟩
  · intro v h
    cases h with
    | single h => exact h.elim
    | tail _ h => exact h.elim
  · intro v
    rw [Subsingleton.elim v singleLeaf.root]
  · intro _
    refine ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun _ => 0, ?_⟩
    intro e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      change (SimpleGraph.fromRel singleLeaf.graph.Adj).Adj a b at he
      exact (he.2.elim id id).elim
  · cases f <;> simp [htc, hg]

/-- With one leaf there is exactly one rooted graph in each of the eight classes, up to
root- and label-preserving isomorphism: the single labelled vertex, with no arcs.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, Lemma 3.1, Fig. 2 (leaf term). -/
theorem graphCount_one (outer : Bool) (f : Family) : graphCount outer f 1 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quot.mk _ ⟨singleLeaf, singleLeaf_mem outer f⟩, ?_⟩
  intro q
  induction q using Quot.ind with
  | _ p =>
    apply Quot.sound
    have hs : p.val.size = 1 := p.property.1.2.2.2.1.elim (·.2) (fun h => by omega)
    let e : Fin p.val.size ≃ Fin singleLeaf.size := finCongr hs
    refine ⟨e, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun a b => ?_⟩
    apply iff_false_intro
    intro hab
    have he : a = b := e.injective (Subsingleton.elim _ _)
    exact p.property.1.1 b (Relation.TransGen.single (he ▸ hab))

end Phylogenetics.LevelTwo
