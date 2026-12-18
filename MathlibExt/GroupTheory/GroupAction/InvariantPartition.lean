/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Invariant partitions of a group action

A partition of a set on which a group acts is invariant when every element of the group permutes
its parts.

## Main definitions

* `MulAction.IsInvariantPartition`: a partition of `X` whose set of parts is carried to itself by
  every element of `G`.

## Basic properties

* `MulAction.isInvariantPartition_iff`: it suffices that every translate of a part is a part.
* `MulAction.IsInvariantPartition.isBlockSystem`: the parts of an invariant partition are blocks,
  so an invariant partition is a block system in the sense of `MulAction.IsBlockSystem`.
* `MulAction.isInvariantPartition_orbits`: the partition of `X` into orbits is invariant.

## Implementation notes

`MulAction.IsBlockSystem` only asks for a partition into blocks. That is weaker than invariance,
even for the regular action of a cyclic group of order `4` on itself, where the partition into one
coset of the subgroup of order `2` and two singletons is a block system but is not invariant; see
the tests.

## References

* [J. S. Milne, *Group Theory* (version 4.01, Chapter 4, "Primitive actions",
  p. 72)][milne2025gt]
-/

@[expose] public section

open scoped Pointwise

namespace MulAction

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- **Invariant partition of a group action.** Let a group $G$ act on a set $X$. A partition
$\mathcal{P}$ of $X$, a set of nonempty, pairwise disjoint subsets of $X$ whose union is $X$, is
*invariant* under $G$ if every $g \in G$ permutes its parts: for every subset $A \subseteq X$,
$A \in \mathcal{P}$ if and only if $gA \in \mathcal{P}$, where $gA = \{g \cdot a : a \in A\}$.

Source: [J. S. Milne, *Group Theory* (version 4.01, Chapter 4, "Primitive actions", the
definition before Example 4.40, p. 72)][milne2025gt], where such a partition is said to be
stabilized by $G$. -/
def IsInvariantPartition (P : Set (Set X)) : Prop :=
  Setoid.IsPartition P ∧ ∀ (g : G) (A : Set X), A ∈ P ↔ g • A ∈ P

variable {G}

-- Invariance needs only one direction: if every translate of a part is a part, then a set whose
-- translate by `g` is a part is the translate by `g⁻¹` of that part, so it is a part too.
theorem isInvariantPartition_iff {P : Set (Set X)} :
    IsInvariantPartition G P ↔ Setoid.IsPartition P ∧ ∀ (g : G), ∀ A ∈ P, g • A ∈ P := by
  refine ⟨fun hP => ⟨hP.1, fun g A hA => (hP.2 g A).1 hA⟩, fun ⟨hP, h⟩ => ⟨hP, fun g A => ?_⟩⟩
  refine ⟨h g A, fun hA => ?_⟩
  simpa only [inv_smul_smul] using h g⁻¹ (g • A) hA

-- The parts of an invariant partition are blocks: a translate of a part is again a part, and two
-- parts of a partition are equal or disjoint.
theorem IsInvariantPartition.isBlockSystem {P : Set (Set X)} (hP : IsInvariantPartition G P) :
    IsBlockSystem G P := by
  refine ⟨hP.1, fun B hB => ?_⟩
  rw [isBlock_iff_smul_eq_or_disjoint]
  intro g
  by_cases h : g • B = B
  · exact Or.inl h
  · exact Or.inr (hP.1.pairwiseDisjoint ((hP.2 g B).1 hB) hB h)

variable (G X)

-- The orbits of the action form an invariant partition: every element of `G` fixes each orbit.
theorem isInvariantPartition_orbits :
    IsInvariantPartition G (Set.range fun x : X => orbit G x) := by
  refine isInvariantPartition_iff.2 ⟨IsPartition.of_orbits, ?_⟩
  rintro g _ ⟨x, rfl⟩
  exact ⟨x, (smul_orbit g x).symm⟩

end MulAction
