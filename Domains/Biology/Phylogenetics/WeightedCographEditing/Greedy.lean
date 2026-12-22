/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.WeightedCographEditing.RelationTree

/-! # Recursive minimum-cut corrections -/

open Finset SimpleGraph
open scoped ENNReal
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

@[expose] public section

namespace Domains.Biology.Phylogenetics.WeightedCographEditing

variable {V S : Type*} [Fintype V] [Fintype S]

/-- The two possible ways to edit across the root split: duplication deletes the crossing
edges, while speciation inserts the missing crossing pairs.

Source: Dondi, Lafond and El-Mabrouk, [A bounded approximation algorithm](https://doi.org/10.1186/s13015-017-0096-x). -/
noncomputable def crossCost (w : Sym2 V → ℝ≥0∞) (G : SimpleGraph V) (event : Event)
    (X Y : Finset V) : ℝ≥0∞ := by
  classical
  let E := match event with | .dup => edges G | .spec => edges Gᶜ
  exact ∑ e ∈ E.filter (fun e => ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)), w e

/-- The admissible species-consistent root speciation cut on the current gene set. The node
`p` is the least common ancestor of the species present. Its two children put all species
in the two groups into their respective clades. The groups can be swapped. When only one
species is present no such nonempty split exists.

Source: Dondi, Lafond and El-Mabrouk, [discussion preceding Theorem 3](https://doi.org/10.1186/s13015-017-0096-x).

Using the least common ancestor instead of first contracting the restricted species tree
expresses the same two root clades. -/
def SpeciesSplit (T : RootedBinTree S) (species : V → {x // T.IsLeaf x})
    (Z X Y : Finset V) : Prop :=
  ∃ p a b, a ≠ b ∧ T.parent a = some p ∧ T.parent b = some p ∧
    (∀ x ∈ Z, T.Le (species x).val p) ∧
    (∀ q, (∀ x ∈ Z, T.Le (species x).val q) → T.Le p q) ∧
    (∀ x ∈ X, T.Le (species x).val a) ∧ (∀ y ∈ Y, T.Le (species y).val b)

/-- A cut partitions the current gene set into two nonempty blocks. Duplication cuts are always
eligible. A speciation cut is eligible when permitted by `canSpec` (all cuts in MinWES, only
the two clades of the restricted species tree in MinWEC).

Source: Dondi, Lafond and El-Mabrouk, [algorithms preceding Theorems 2–3](https://doi.org/10.1186/s13015-017-0096-x). -/
structure Cut (canSpec : Finset V → Finset V → Finset V → Prop) (Z X Y : Finset V)
    (event : Event) : Prop where
  /-- The left block is nonempty. -/
  left_nonempty : X.Nonempty
  /-- The right block is nonempty. -/
  right_nonempty : Y.Nonempty
  /-- The blocks do not overlap. -/
  disjoint : Disjoint X Y
  /-- The blocks cover the current gene set. -/
  cover : ∀ v, v ∈ Z ↔ v ∈ X ∨ v ∈ Y
  /-- A speciation must meet the given constraint. -/
  spec_allowed : event = .spec → canSpec Z X Y

/-- The set-valued semantics of the greedy min-cut algorithms, permitting any minimum cut
at a tie. A subproblem is unchanged on at most one vertex; a larger subproblem minimizes
crossing cost among the eligible cuts, makes the required crossing pairs uniformly present or
absent, and recurses independently on both blocks. `H` represents the output on the current
set only; adjacency outside it is ignored.

Source: Dondi, Lafond and El-Mabrouk, [MinCut-Cograph-Editing and its consistent variant](https://doi.org/10.1186/s13015-017-0096-x). -/
inductive GreedyOn (w : Sym2 V → ℝ≥0∞) (canSpec : Finset V → Finset V → Finset V → Prop)
    (G H : SimpleGraph V) : Finset V → Prop where
  | small {Z : Finset V} (h : Z.card ≤ 1) : GreedyOn w canSpec G H Z
  | step {Z X Y : Finset V} {event : Event} (cut : Cut canSpec Z X Y event)
      (minimum : ∀ X' Y' event', Cut canSpec Z X' Y' event' →
        crossCost w G event X Y ≤ crossCost w G event' X' Y')
      (crossing : ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y ↔ event = .spec)
      (left : GreedyOn w canSpec G H X) (right : GreedyOn w canSpec G H Y) :
      GreedyOn w canSpec G H Z

/-- The optimum of the species-consistent correction problem restricted to a set of genes.
The graph on the original vertex type is used only through its induced subgraph on the set.

Source: Dondi, Lafond and El-Mabrouk, [MinWEC and the proof of Theorem 3](https://doi.org/10.1186/s13015-017-0096-x). -/
noncomputable def optWECOn (T : RootedBinTree S) (species : V → {x // T.IsLeaf x})
    (w : Sym2 V → ℝ≥0∞) (G : SimpleGraph V) (Z : Finset V) : ℝ≥0∞ :=
  ⨅ H : {H : SimpleGraph V // Consistent T (fun x : (Z : Set V) => species x.val)
    (H.induce (Z : Set V))}, costOn w G H.val Z

end Domains.Biology.Phylogenetics.WeightedCographEditing
