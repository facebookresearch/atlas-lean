/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.WeightedCographEditing.Basic
public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal

/-! # Relation graphs displayed by duplication/speciation trees -/

open Finset SimpleGraph
open scoped ENNReal
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

@[expose] public section

namespace Domains.Biology.Phylogenetics.WeightedCographEditing

/-- The two labels of an internal gene-tree node.

Source: Dondi, Lafond and El-Mabrouk, [Trees and orthology relations](https://doi.org/10.1186/s13015-017-0096-x). -/
inductive Event where
  | dup
  | spec
  deriving DecidableEq

/-- A duplication/speciation tree has the given genes as its leaves, with each internal node
labelled as a duplication or speciation. Leaf labels on `event` are ignored.

Source: Dondi, Lafond and El-Mabrouk, [Trees and orthology relations](https://doi.org/10.1186/s13015-017-0096-x). -/
structure DSTree (V N : Type*) [Fintype N] where
  /-- The underlying rooted binary tree. -/
  tree : RootedBinTree N
  /-- The gene identities of the leaves. -/
  leaf : V ≃ {x // tree.IsLeaf x}
  /-- The event labels of the internal vertices. -/
  event : N → Event

variable {N S V : Type*} [Fintype N] [Fintype S]

/-- `p` is the least common ancestor of `x` and `y`, allowing a node to be its own ancestor.

Source: Dondi, Lafond and El-Mabrouk, [Trees](https://doi.org/10.1186/s13015-017-0096-x). -/
def IsLCA (T : RootedBinTree N) (x y p : N) : Prop :=
  T.Le x p ∧ T.Le y p ∧ ∀ q, T.Le x q → T.Le y q → T.Le p q

/-- The relation graph displayed by a duplication/speciation tree: distinct leaves are
adjacent if their least common ancestor is a speciation node.

Source: Dondi, Lafond and El-Mabrouk, [Relation graphs](https://doi.org/10.1186/s13015-017-0096-x). -/
def DSTree.relationGraph (T : DSTree V N) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ p, IsLCA T.tree (T.leaf x).val (T.leaf y).val p ∧ T.event p = .spec
  symm := ⟨fun _ _ ⟨hne, p, ⟨hx, hy, hleast⟩, hs⟩ =>
    ⟨hne.symm, p, ⟨hy, hx, fun q hq₁ hq₂ => hleast q hq₂ hq₁⟩, hs⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A graph is satisfiable if a finite rooted binary duplication/speciation tree displays it.
The finite node type is indexed by its size so the predicate does not depend on a choice
of universe for internal nodes.

Source: Dondi, Lafond and El-Mabrouk, [Relation graphs](https://doi.org/10.1186/s13015-017-0096-x). -/
def Satisfiable (G : SimpleGraph V) : Prop :=
  ∃ n, ∃ T : DSTree V (Fin n), T.relationGraph = G

/-- At each speciation the images of the two children under the LCA reconciliation are
incomparable by ancestry. Duplication nodes need not satisfy this condition.

Source: Dondi, Lafond and El-Mabrouk, [Definition 1](https://doi.org/10.1186/s13015-017-0096-x). -/
def DSTree.Consistent (T : DSTree V N) (speciesTree : RootedBinTree S)
    (species : V → {x // speciesTree.IsLeaf x}) : Prop :=
  ∃ label : N → S, (∀ x, label (T.leaf x).val = (species x).val) ∧
    ∃ f : N → S, IsLCAReconciliation T.tree speciesTree label f ∧
      ∀ p x y, T.event p = .spec → T.tree.parent x = some p →
        T.tree.parent y = some p → x ≠ y → ¬ speciesTree.Le (f x) (f y) ∧
          ¬ speciesTree.Le (f y) (f x)

/-- The relation graph is species-consistent if a species-consistent DS-tree displays it.

Source: Dondi, Lafond and El-Mabrouk, [Definition 2](https://doi.org/10.1186/s13015-017-0096-x). -/
def Consistent (speciesTree : RootedBinTree S) (species : V → {x // speciesTree.IsLeaf x})
    (G : SimpleGraph V) : Prop :=
  ∃ n, ∃ T : DSTree V (Fin n), T.relationGraph = G ∧ T.Consistent speciesTree species

/-- A species-consistent relation graph is satisfiable when the species constraint is forgotten.

Source: Dondi, Lafond and El-Mabrouk, [Definitions 1–2](https://doi.org/10.1186/s13015-017-0096-x).

Derived here by taking the same DS-tree. -/
theorem Consistent.satisfiable {speciesTree : RootedBinTree S}
    {species : V → {x // speciesTree.IsLeaf x}} {G : SimpleGraph V}
    (h : Consistent speciesTree species G) : Satisfiable G := by
  obtain ⟨n, T, hG, _⟩ := h
  exact ⟨n, T, hG⟩

end Domains.Biology.Phylogenetics.WeightedCographEditing
