/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/InfiniteMatroidCorollaries.lean` (OpenAI, `openai/math` at `3344da59`):
Copyright (c) OpenAI.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: the family predicates and separate covering and packing criteria.
-/

module

public import Mathlib.Combinatorics.Matroid.Closure

/-!
# Separate infinite matroid covering and packing criteria

The definitions distinguish the restriction criterion for covering from the
criterion for packing, which contracts onto the retained subset. Neither
criterion assumes that the matroid ground sets are finite.

## References

* OpenAI, [`ComparatorChallenges/InfiniteMatroidCorollaries.lean`, lines 92–106][comparator].

[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/InfiniteMatroidCorollaries.lean#L92-L106
-/

public section

namespace Matroid.SeparatePackingCovering

open Set

/-- **Covering by a matroid family.** Choose one independent set in each matroid of the family so
that the union of the chosen sets is exactly `F`. The independent sets may overlap. -/
def FamilyCovering {α ι : Type*} (F : Set α) (M : ι → Matroid α) : Prop :=
  ∃ I : ι → Set α, (∀ i, (M i).Indep (I i)) ∧ (⋃ i, I i) = F

/-- **Packing by a matroid family.** Choose one spanning set in each matroid of the family, with
sets chosen at distinct indices disjoint. -/
def FamilyPacking {α ι : Type*} (M : ι → Matroid α) : Prop :=
  ∃ S : ι → Set α, (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧ ∀ i, (M i).Spanning (S i)

/-- **Witnesses for a family covering.** A covering is equivalent to the existence of a family of
independent sets whose union is the prescribed set. -/
lemma familyCovering_iff {α ι : Type*} {F : Set α} {M : ι → Matroid α} :
    FamilyCovering F M ↔
      ∃ I : ι → Set α, (∀ i, (M i).Indep (I i)) ∧ (⋃ i, I i) = F :=
  Iff.rfl

/-- **Witnesses for a family packing.** A packing is equivalent to the existence of a pairwise
disjoint family of spanning sets. -/
lemma familyPacking_iff {α ι : Type*} {M : ι → Matroid α} :
    FamilyPacking M ↔
      ∃ S : ι → Set α, (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧ ∀ i, (M i).Spanning (S i) :=
  Iff.rfl

/-- **Separate covering criterion.** A family covers `F` if and only if for every `Y ⊆ F`, a
packing in the restrictions to `Y` implies a covering of `Y` in those restrictions. -/
def CoveringCriterion {α ι : Type*} (F : Set α) (M : ι → Matroid α) : Prop :=
  FamilyCovering F M ↔ ∀ Y ⊆ F,
    FamilyPacking (fun i ↦ M i ↾ Y) → FamilyCovering Y (fun i ↦ M i ↾ Y)

/-- **Separate packing criterion.** A family has a packing if and only if for every `Y ⊆ F`, a
covering of `Y` in the contractions onto `Y` implies a packing in those contractions. Contraction
onto the retained set `Y` means dual, restrict to `Y`, then dual again. -/
def PackingCriterion {α ι : Type*} (F : Set α) (M : ι → Matroid α) : Prop :=
  FamilyPacking M ↔ ∀ Y ⊆ F,
    FamilyCovering Y (fun i ↦ ((M i).dual ↾ Y).dual) →
      FamilyPacking (fun i ↦ ((M i).dual ↾ Y).dual)

end Matroid.SeparatePackingCovering
