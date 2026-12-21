/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation

/-!
# Correspondence between node-based and stem-based trees

Canonical node-labelled and planted edge-labelled rooted trees, Algorithms A and B,
subtrees and clades. The correspondence theorem includes arbitrary branching and a
branching counterexample to using vertex clades for stem-based trees.

Source: J. Martin, D. Blackburn and E. O. Wiley, "Are node-based and stem-based clades
equivalent? Insights from graph theory", PLoS Currents Tree of Life (2010), Algorithms A and B,
Theorem 1 and the discussion of monophyly, https://doi.org/10.1371/currents.RRN1196.
-/

@[expose] public section

namespace WantedExt.Biology.NodeStemCorrespondenceWanted

/-- A tree with edges directed from parent to child, with no ordering or restriction on children.
Every vertex is reachable from the root; the root has no parent and every other vertex has
exactly one parent. -/
structure RootedTree (V : Type*) where
  graph : Digraph V
  root : V
  no_parent : ∀ v, ¬ graph.Adj v root
  unique_parent : ∀ v, v ≠ root → ∃! p, graph.Adj p v
  reachable : ∀ v, Relation.ReflTransGen graph.Adj root v

/-- A node-based tree: a rooted tree whose vertices are `n` vertices labelled `1, …, n` (any of
them may be the root); the vertex `i` of `Fin n` carries the label `i + 1`. -/
abbrev NodeTree (n : ℕ) := RootedTree (Fin n)

/-- Canonical representatives of planted edge-labelled trees, up to label-preserving isomorphism.
The root is `none`; `some i` identifies the child of the edge labelled `i.val + 1`, rather than
a retained vertex label. Thus there are `n + 1` vertices, and each edge is indexed by its child. -/
structure StemTree (n : ℕ) extends RootedTree (Option (Fin n)) where
  root_eq : root = none
  planted : ∃! s : Fin n, graph.Adj none (some s)

/-- The label of an edge is the coordinate of its child. -/
def edgeLabel {n : ℕ} (U : StemTree n)
    (edge : {p : Option (Fin n) × Option (Fin n) // U.graph.Adj p.1 p.2}) : Fin n :=
  match h : edge.val.2 with
  | some v => v
  | none => (U.no_parent edge.val.1 (by simpa [U.root_eq, h] using edge.property)).elim

/-- Algorithm A adds the root and its stem, transfers each child label to its incoming edge,
and erases vertex labels, using the canonical coordinates of `StemTree`. -/
def AlgorithmA {n : ℕ} (T : NodeTree n) (U : StemTree n) : Prop :=
  (∀ v, U.graph.Adj none (some v) ↔ v = T.root) ∧
    (∀ v w, U.graph.Adj (some v) (some w) ↔ T.graph.Adj v w)

/-- Algorithm B labels children by their incoming edges, deletes the root and its unique edge,
and makes that edge's child the new root. -/
def AlgorithmB {n : ℕ} (U : StemTree n) (T : NodeTree n) : Prop :=
  U.graph.Adj none (some T.root) ∧
    (∀ v w, T.graph.Adj v w ↔ U.graph.Adj (some v) (some w))

/-- Vertex sets of general subtrees: a nonempty set with a top vertex from which every selected
vertex is reachable through selected vertices. Descendant closure is not required. -/
def IsNodeSubtree {n : ℕ} (T : NodeTree n) (S : Set (Fin n)) : Prop :=
  ∃ v ∈ S, ∀ w ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ T.graph.Adj a b) v w

/-- Edge-label sets of planted subtrees: a nonempty set with a distinguished stem edge from
which every selected edge is reachable through selected edges. In the canonical coordinates,
`U.graph.Adj (some a) (some b)` says that the edge labelled `b` follows the edge labelled `a`.
Descendant closure is not required. -/
def IsPlantedSubtreeEdges {n : ℕ} (U : StemTree n) (S : Set (Fin n)) : Prop :=
  ∃ v ∈ S, ∀ w ∈ S,
    Relation.ReflTransGen
      (fun a b => a ∈ S ∧ b ∈ S ∧ U.graph.Adj (some a) (some b)) v w

/-- The vertex labels of the subtree containing an ancestor and all its descendants. -/
def nodeClade {n : ℕ} (T : NodeTree n) (v : Fin n) : Set (Fin n) :=
  {w | Relation.ReflTransGen T.graph.Adj v w}

/-- The edge labels of the planted subtree below the edge labelled `v`, including that stem.
Its vertices consist of the stem's parent, its child and all the child's descendants. -/
def stemClade {n : ℕ} (U : StemTree n) (v : Fin n) : Set (Fin n) :=
  {w | Relation.ReflTransGen U.graph.Adj (some v) (some w)}

/-- A monophyletic group in a node-based tree: an ancestor together with all its descendants. -/
def IsNodeClade {n : ℕ} (T : NodeTree n) (S : Set (Fin n)) : Prop :=
  ∃ v, S = nodeClade T v

/-- A stem-based clade uses a stem edge and includes every edge below it. -/
def IsStemClade {n : ℕ} (U : StemTree n) (S : Set (Fin n)) : Prop :=
  ∃ v, S = stemClade U v

/-- Edge labels in the subtree rooted at a vertex, excluding its incoming stem edge. -/
def vertexCladeEdges {n : ℕ} (U : StemTree n) (v : Option (Fin n)) : Set (Fin n) :=
  {w | Relation.TransGen U.graph.Adj v (some w)}

private def addStem {n : ℕ} (T : NodeTree n) : StemTree n where
  graph := ⟨fun p q => match p, q with
    | none, some w => w = T.root
    | some v, some w => T.graph.Adj v w
    | _, none => False⟩
  root := none
  no_parent := by intro v; cases v <;> exact id
  unique_parent := by
    intro v hv
    cases v with
    | none => exact (hv rfl).elim
    | some v =>
      by_cases h : v = T.root
      · subst v
        refine ⟨none, rfl, ?_⟩
        intro p hp
        cases p with
        | none => rfl
        | some p => exact (T.no_parent p hp).elim
      · obtain ⟨p, hp, hu⟩ := T.unique_parent v h
        refine ⟨some p, hp, ?_⟩
        intro q hq
        cases q with
        | none => exact (h hq).elim
        | some q => exact congrArg some (hu q hq)
  reachable := by
    intro v
    cases v with
    | none => exact .refl
    | some v =>
      exact (T.reachable v |>.lift some (fun _ _ h => h)).head rfl
  root_eq := rfl
  planted := ⟨T.root, rfl, fun _ h => h⟩

private theorem projectPath {n : ℕ} (U : StemTree n) (s : Fin n)
    (hs : ∀ w, U.graph.Adj none (some w) → w = s)
    {a b : Option (Fin n)} (h : Relation.ReflTransGen U.graph.Adj a b) :
    Relation.ReflTransGen (fun v w => U.graph.Adj (some v) (some w))
      (a.getD s) (b.getD s) := by
  apply h.lift' (fun v => v.getD s)
  intro p q hpq
  cases q with
  | none => exact (U.no_parent p (by simpa [U.root_eq] using hpq)).elim
  | some q =>
    cases p with
    | none =>
      change Relation.ReflTransGen (fun v w => U.graph.Adj (some v) (some w)) s q
      rw [hs q hpq]
    | some p => exact .single hpq

private noncomputable def removeStem {n : ℕ} (U : StemTree n) : NodeTree n where
  graph := ⟨fun v w => U.graph.Adj (some v) (some w)⟩
  root := U.planted.choose
  no_parent := by
    intro v h
    obtain ⟨p, _, hu⟩ := U.unique_parent (some U.planted.choose)
      (by simp [U.root_eq])
    have hn := hu none U.planted.choose_spec.1
    have hv := hu (some v) h
    exact Option.some_ne_none v (hv.trans hn.symm)
  unique_parent := by
    intro v hv
    obtain ⟨p, hp, hu⟩ := U.unique_parent (some v) (by simp [U.root_eq])
    cases p with
    | none => exact (hv (U.planted.choose_spec.2 v hp)).elim
    | some p =>
      refine ⟨p, hp, ?_⟩
      intro q hq
      exact Option.some.inj (hu (some q) hq)
  reachable := by
    intro v
    simpa [U.root_eq] using projectPath U U.planted.choose
      U.planted.choose_spec.2 (U.reachable (some v))

private theorem remove_add {n : ℕ} (T : NodeTree n) : removeStem (addStem T) = T := by
  have hr : (removeStem (addStem T)).root = T.root :=
    (addStem T).planted.choose_spec.1
  cases T
  simp_all [removeStem, addStem]

private theorem add_remove {n : ℕ} (U : StemTree n) : addStem (removeStem U) = U := by
  have hg : (addStem (removeStem U)).graph = U.graph := by
    apply Digraph.ext
    funext p q
    apply propext
    cases q with
    | none =>
      have hn : ¬ U.graph.Adj p none := by simpa [U.root_eq] using U.no_parent p
      cases p <;> simp [addStem, hn]
    | some q =>
      cases p with
      | none =>
        exact (show U.graph.Adj none (some q) ↔ q = U.planted.choose from
          ⟨U.planted.choose_spec.2 q, fun h => h ▸ U.planted.choose_spec.1⟩).symm
      | some p => rfl
  have hr := U.root_eq
  cases U with
  | mk t hroot hplant =>
    cases t
    simp_all [StemTree.mk.injEq, RootedTree.mk.injEq, addStem]

private noncomputable def correspondence (n : ℕ) : NodeTree n ≃ StemTree n where
  toFun := addStem
  invFun := removeStem
  left_inv := remove_add
  right_inv := add_remove

private theorem label_bijective {n : ℕ} (U : StemTree n) :
    Function.Bijective (edgeLabel U) := by
  have hc (e : {p : Option (Fin n) × Option (Fin n) // U.graph.Adj p.1 p.2}) :
      e.val.2 = some (edgeLabel U e) := by
    obtain ⟨⟨p, q⟩, h⟩ := e
    cases q with
    | none => exact (U.no_parent p (by simpa [U.root_eq] using h)).elim
    | some q => rfl
  constructor
  · intro e f h
    have hq : e.val.2 = f.val.2 := (hc e).trans ((congrArg some h).trans (hc f).symm)
    have hne : e.val.2 ≠ U.root := by rw [hc e, U.root_eq]; simp
    obtain ⟨p, _, hu⟩ := U.unique_parent e.val.2 hne
    have hp : e.val.1 = f.val.1 :=
      (hu _ e.property).trans (hu _ (hq.symm ▸ f.property)).symm
    exact Subtype.ext (Prod.ext hp hq)
  · intro v
    obtain ⟨p, hp, _⟩ := U.unique_parent (some v) (by simp [U.root_eq])
    exact ⟨⟨(p, some v), hp⟩, rfl⟩

private theorem clades_match {n : ℕ} (T : NodeTree n) (v : Fin n) :
    nodeClade T v = stemClade (addStem T) v := by
  ext w
  constructor
  · intro h
    exact Relation.ReflTransGen.lift some (p := (addStem T).graph.Adj)
      (fun _ _ h => h) v w h
  · intro h
    exact projectPath (addStem T) T.root (fun _ h => h) h

private def fork : NodeTree 3 where
  graph := ⟨fun v w => v = 0 ∧ w ≠ 0⟩
  root := 0
  no_parent := by intro v h; exact h.2 rfl
  unique_parent := by intro v hv; exact ⟨0, ⟨rfl, hv⟩, fun _ h => h.1⟩
  reachable := by
    intro v
    by_cases h : v = 0
    · subst v; exact .refl
    · exact .single ⟨rfl, h⟩

private theorem fork_leaf (v : Fin 3) (hv : v ≠ 0) (w : Fin 3) :
    Relation.ReflTransGen fork.graph.Adj v w ↔ w = v :=
  Relation.reflTransGen_iff_eq (fun _ h => hv h.1)

private theorem fork_edges :
    vertexCladeEdges (addStem fork) (some 0) = {w | w ≠ 0} := by
  ext w
  constructor
  · intro h
    obtain ⟨q, hq, hqw⟩ := Relation.TransGen.head'_iff.mp h
    cases q with
    | none => exact hq.elim
    | some a =>
      have hw : w = a := (fork_leaf a hq.2 w).mp
        (projectPath (addStem fork) 0 (fun _ h => h) hqw)
      exact hw ▸ hq.2
  · intro hw
    exact Relation.TransGen.single ⟨rfl, hw⟩

private theorem fork_not_subtree :
    ¬ IsNodeSubtree fork (vertexCladeEdges (addStem fork) (some 0)) := by
  rw [fork_edges]
  rintro ⟨v, hv, h⟩
  have h₁ : (1 : Fin 3) = v := (fork_leaf v hv 1).mp
    (Relation.ReflTransGen.mono (fun _ _ h => h.2.2) v 1 (h 1 (by decide)))
  have h₂ : (2 : Fin 3) = v := (fork_leaf v hv 2).mp
    (Relation.ReflTransGen.mono (fun _ _ h => h.2.2) v 2 (h 2 (by decide)))
  exact (by decide : (1 : Fin 3) ≠ 2) (h₁.trans h₂.symm)

private theorem fork_not_clade :
    ¬ IsNodeClade fork (vertexCladeEdges (addStem fork) (some 0)) := by
  rw [fork_edges]
  rintro ⟨v, h⟩
  have hv : v ≠ 0 := by
    change v ∈ {w : Fin 3 | w ≠ 0}
    rw [h]
    exact Relation.ReflTransGen.refl
  have h₁ : (1 : Fin 3) = v := (fork_leaf v hv 1).mp (by
    change (1 : Fin 3) ∈ nodeClade fork v
    rw [← h]
    decide)
  have h₂ : (2 : Fin 3) = v := (fork_leaf v hv 2).mp (by
    change (2 : Fin 3) ∈ nodeClade fork v
    rw [← h]
    decide)
  exact (by decide : (1 : Fin 3) ≠ 2) (h₁.trans h₂.symm)

/-- Algorithms A and B are mutually inverse bijections between rooted trees with all `n`
vertices labelled `1, …, n` and planted trees with `n + 1` vertices and all `n` edges labelled
`1, …, n`. Nonemptiness is intrinsic to the stored root, so there are no such trees for `n = 0`.
Canonical representatives identify each non-root stem-tree vertex by its incoming edge label;
no vertex identities or planar ordering survive the erasure of labels.

The bijection permits arbitrary branching, including polytomies. Vertex sets of general
subtrees correspond exactly to edge sets of planted subtrees. Under the source's convention,
a proper subtree consists of a vertex and all its descendants; it may be the whole tree.
These correspond to proper planted subtrees containing a stem and all edges below it.
Consequently vertex-based and stem-based clades describe the same monophyletic groups when
applied to their respective tree types. A branching non-planted subtree gives a counterexample:
its edge labels need not even form a subtree in the corresponding node-based tree, and applying
a vertex-based clade definition to a stem-based tree can produce a non-monophyletic group.

Source: J. Martin, D. Blackburn and E. O. Wiley, "Are node-based and stem-based clades
equivalent? Insights from graph theory", PLoS Currents Tree of Life (2010), Algorithms A and B,
Theorem 1 and the discussion of monophyly, https://doi.org/10.1371/currents.RRN1196. -/
public theorem nodeStemCorrespondence :
    (∀ n : ℕ, ∃ e : NodeTree n ≃ StemTree n,
      (∀ T, AlgorithmA T (e T)) ∧
      (∀ U, AlgorithmB U (e.symm U)) ∧
      (∀ U : StemTree n, Function.Bijective (edgeLabel U)) ∧
      (∀ T S, IsNodeSubtree T S ↔ IsPlantedSubtreeEdges (e T) S) ∧
      (∀ T v, nodeClade T v = stemClade (e T) v) ∧
      (∀ T S, IsNodeClade T S ↔ IsStemClade (e T) S)) ∧
    (∃ T : NodeTree 3, ∃ U : StemTree 3, AlgorithmA T U ∧
      ∃ v a b : Fin 3, a ≠ b ∧
        U.graph.Adj (some v) (some a) ∧ U.graph.Adj (some v) (some b) ∧
        ¬ IsNodeSubtree T (vertexCladeEdges U (some v)) ∧
        ¬ IsNodeClade T (vertexCladeEdges U (some v)))
    := by
  constructor
  · intro n
    refine ⟨correspondence n, ?_, ?_, label_bijective, ?_, clades_match, ?_⟩
    · intro T
      exact ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    · intro U
      exact ⟨U.planted.choose_spec.1, fun _ _ => Iff.rfl⟩
    · intro T S
      rfl
    · intro T S
      simp only [IsNodeClade, IsStemClade, clades_match]
      rfl
  · refine ⟨fork, addStem fork, ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
      0, 1, 2, by decide, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩,
      fork_not_subtree, fork_not_clade⟩

end WantedExt.Biology.NodeStemCorrespondenceWanted
