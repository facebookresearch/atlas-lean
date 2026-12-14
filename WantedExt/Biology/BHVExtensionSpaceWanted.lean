/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

/-!
# Extension space of a tree in BHV tree space

A metric phylogenetic tree is recorded here by its weighted split system: a nonnegative
weight on each split of the leaf set, supported on a pairwise compatible set. Its additive
distance between two leaves is the total weight of the splits that separate them.

Tree dimensionality reduction to a smaller leaf set `L` is the passage to the induced
subtree. The source's Proposition 2.5 states it on distances: the additive distance matrix of
the reduced tree is the `L × L` submatrix of the original. That is the form used here, so
that reduction is defined without the projection matrix and the theorem below has content.

On splits, reduction projects `P` to `P ∩ L` and **discards** the projection when one side is
empty. `ExtensionEquation` is the source's system `M x = w`: for each split `P` of the target
tree, the weights of the splits of the big tree that project onto `P` sum to the weight of
`P`. Splits that are discarded appear in no equation, so their weights are free; these are
the pendant edges of the removed leaves.

`extensionEquation_iff_reducesTo` states the source's Theorem 3.12 in this form: for a weight
vector supported on an orthant whose splits reduce onto exactly the target's splits, solving
the system is the same as reducing to the target tree.

**A defect in the source, not repaired here.** Section 3.3.2 asserts that each column of the
projection matrix has a unique nonzero entry, and the note after Definition 3.9 that the
splits of the big tree are partitioned into `2n - 3` classes. Both contradict the discard rule
of Section 2: a pendant split of a removed leaf projects to an empty side and is discarded, so
its column is zero and it lies in no class. The statement below does not use either assertion;
it uses only the matrix as defined entrywise, under which a discarded split simply has a zero
column. The graph page repeats the source's wording and is left unedited; see the page problem
filed for it.

## References

* [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different leaf
  sets* (§2, Definition 2.4 and Proposition 2.5; §3, Definition 3.9 and Theorem 3.12; §3.3.2,
  the projection matrix)][grindstaff2019geometric]
-/

@[expose] public section

namespace WantedExt.Biology.BHVExtensionSpaceWanted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The split `P | Pᶜ` separates the leaves `a` and `b`.

Source: [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different
leaf sets* (§2, splits of a leaf set)][grindstaff2019geometric]. -/
def Separates (P : Finset V) (a b : V) : Prop := (a ∈ P) ≠ (b ∈ P)

instance (P : Finset V) (a b : V) : Decidable (Separates P a b) := by
  unfold Separates; infer_instance

/-- The additive distance between two leaves under a weighted split system: the total weight
of the splits separating them.

Source: [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different
leaf sets* (§2, the additive distance matrix of a metric tree)][grindstaff2019geometric]. -/
noncomputable def splitDist (x : Finset V → ℝ) (a b : V) : ℝ :=
  ∑ P : Finset V, if Separates P a b then x P else 0

/-- A split is *proper for* `L` when both of its sides meet `L`; otherwise its projection onto
`L` has an empty side and the source discards it.

Source: [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different
leaf sets* (§2, "one of (P ∩ L) or (Pᶜ ∩ L) may be empty, in which case we would then discard
this split")][grindstaff2019geometric]. -/
def ProperFor (L P : Finset V) : Prop := (P ∩ L).Nonempty ∧ (L \ P).Nonempty

/-- The split `P` of the big leaf set reduces onto the split `P'` of `L`. A split of `L` is
recorded by one of its sides, so either side of the projection may name it.

Source: [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different
leaf sets* (§2, the projection of a split onto a leaf set)][grindstaff2019geometric]. -/
def ReducesToSplit (L P P' : Finset V) : Prop :=
  ProperFor L P ∧ (P ∩ L = P' ∩ L ∨ P ∩ L = L \ P')

instance (L P P' : Finset V) : Decidable (ReducesToSplit L P P') := by
  unfold ReducesToSplit ProperFor; infer_instance

/-- A weighted split system is a *tree weighting*: nonnegative, and its support is pairwise
compatible, which is the condition for the weights to come from a metric tree.

Compatibility is taken in the form of the source's Definition 2.2: one of the four pairwise
intersections is empty.

Source: [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different
leaf sets* (§2, Definition 2.2 and the correspondence between trees and weighted compatible
split systems)][grindstaff2019geometric]. -/
structure IsTreeWeighting (x : Finset V → ℝ) : Prop where
  /-- Every weight is nonnegative. -/
  nonneg : ∀ P, 0 ≤ x P
  /-- Two splits of positive weight are compatible. -/
  compatible : ∀ P Q, 0 < x P → 0 < x Q →
    P ∩ Q = ∅ ∨ P \ Q = ∅ ∨ Q \ P = ∅ ∨ P ∪ Q = Finset.univ

/-- The source's system `M x = w` on one orthant: the splits of the big tree that reduce onto
a given split of the target carry total weight equal to that split's weight.

A split that is discarded reduces onto no `P'`, so it occurs in no equation and its weight is
free; those are the removed leaves' pendant edges. This is the matrix as Section 3.3.2 defines
it entrywise, not as its following sentence describes it.

Source: [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different
leaf sets* (§3.3.2, the projection matrix and the system (1))][grindstaff2019geometric]. -/
def ExtensionEquation (L : Finset V) (Q : Finset (Finset V)) (x w : Finset V → ℝ) : Prop :=
  ∀ P', 0 < w P' → ∑ P ∈ Q.filter (fun P => ReducesToSplit L P P'), x P = w P'

/-- The orthant's splits reduce onto exactly the target's splits: the source's condition for
an orthant to lie in the connection space of the target.

Source: [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different
leaf sets* (§3, Proposition 3.6 and Definition 3.9)][grindstaff2019geometric]. -/
def InConnectionSpace (L : Finset V) (Q : Finset (Finset V)) (w : Finset V → ℝ) : Prop :=
  (∀ P' , 0 < w P' → ∃ P ∈ Q, ReducesToSplit L P P') ∧
    ∀ P ∈ Q, ∀ P', ReducesToSplit L P P' → 0 < w P' ∨ ¬ ProperFor L P

/-- **Theorem 3.12 of the source, in the distance form of its Proposition 2.5.** For weights
supported on an orthant of the connection space, satisfying the extension-space system is the
same as reducing to the target tree, where reduction is read on additive distances between the
leaves of `L`.

The equivalence is the source's `E^N_T = Ψ_L⁻¹(T)`: its left side is membership of the
extension space of the orthant, its right side membership of the preimage under tree
dimensionality reduction.

Source: [G. Grindstaff and M. Owen, *Geometric comparison of phylogenetic trees with different
leaf sets* (§3, Theorem 3.12, with Proposition 2.5 for the distance form of
reduction)][grindstaff2019geometric]. -/
theorem_wanted extensionEquation_iff_reducesTo
    (L : Finset V) (Q : Finset (Finset V)) (x w : Finset V → ℝ)
    (hx : IsTreeWeighting x) (hw : IsTreeWeighting w)
    (hsupp : ∀ P, 0 < x P → P ∈ Q) (hconn : InConnectionSpace L Q w) :
    ExtensionEquation L Q x w ↔ ∀ a ∈ L, ∀ b ∈ L, splitDist x a b = splitDist w a b

end WantedExt.Biology.BHVExtensionSpaceWanted
