/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/InfiniteMatroid.lean` (OpenAI, `openai/math` at `3344da59`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: `Matroid.HasPackingCovering`.
-/

module

public import Mathlib.Combinatorics.Matroid.Closure

/-!
# Packing and covering on complementary parts of a matroid ground set

A pair of matroids with the same ground set `E` has a packing-covering partition if `E`
splits into disjoint sets `P` and `C`: the restrictions to `P` have disjoint spanning
sets contained in `P`, and the contractions onto `C` have independent sets contained in
`C` whose union is `C`. Contraction onto `C` means dualize, restrict to `C`, then dualize
again. The covering sets may overlap. Either part may be empty, and the ground set may
be infinite. This is a predicate, not a general existence theorem.

## References

* OpenAI, [`ComparatorChallenges/InfiniteMatroid.lean`, lines 11–21][comparator],
  `OAI.InfiniteMatroidCounterexample.contractOnto` and
  `OAI.InfiniteMatroidCounterexample.HasPackingCovering`.

[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/InfiniteMatroid.lean#L11-L21
-/

public section

namespace Matroid

open Set

/-- **Packing and covering on complementary parts of a matroid ground set.**
`M₀.HasPackingCovering M₁` means the ground sets coincide, say with common ground `E`, and
there are disjoint sets `P` and `C` with `P ∪ C = E`. On `P` there are disjoint sets
`S₀, S₁ ⊆ P` with `Sᵢ` spanning `Mᵢ ↾ P`. On `C` there are sets `I₀, I₁ ⊆ C` with
`Iᵢ` independent in `(Mᵢ.dual ↾ C).dual` and `I₀ ∪ I₁ = C`. The latter matroid is the
contraction onto the retained set `C`, not contraction by `C`. The sets `I₀` and `I₁`
may overlap. Empty parts are allowed (including two empty parts when `E` is empty), and
there is no finiteness condition. This predicate does not assert that every pair has such
a partition.

Source: OpenAI, [`ComparatorChallenges/InfiniteMatroid.lean`, lines 11–21][comparator],
`contractOnto` and `HasPackingCovering`.

[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/InfiniteMatroid.lean#L11-L21
-/
def HasPackingCovering {α : Type*} (M₀ M₁ : Matroid α) : Prop :=
  M₀.E = M₁.E ∧ ∃ P C : Set α, Disjoint P C ∧ P ∪ C = M₀.E ∧
    (∃ S₀ S₁ : Set α, S₀ ⊆ P ∧ S₁ ⊆ P ∧ Disjoint S₀ S₁ ∧
      (M₀ ↾ P).Spanning S₀ ∧ (M₁ ↾ P).Spanning S₁) ∧
    ∃ I₀ I₁ : Set α, I₀ ⊆ C ∧ I₁ ⊆ C ∧ I₀ ∪ I₁ = C ∧
      (M₀.dual ↾ C).dual.Indep I₀ ∧ (M₁.dual ↾ C).dual.Indep I₁

/-- **Packing-covering via one part.** For two matroids on the same ground set `E`,
the choice of `P ⊆ E` determines the partition: its covering part is `E \ P`.
The restrictions to `P` must have disjoint spanning sets, and the independent sets
in the respective contractions onto `E \ P` must have union `E \ P` but need not be
disjoint. Spanning and independence already enforce containment in the respective parts. -/
lemma hasPackingCovering_iff {α : Type*} {M₀ M₁ : Matroid α} :
    M₀.HasPackingCovering M₁ ↔ M₀.E = M₁.E ∧ ∃ P ⊆ M₀.E,
      (∃ S₀ S₁, Disjoint S₀ S₁ ∧ (M₀ ↾ P).Spanning S₀ ∧ (M₁ ↾ P).Spanning S₁) ∧
      ∃ I₀ I₁, I₀ ∪ I₁ = M₀.E \ P ∧
        (M₀.dual ↾ (M₀.E \ P)).dual.Indep I₀ ∧ (M₁.dual ↾ (M₀.E \ P)).dual.Indep I₁ := by
  constructor
  · rintro ⟨hE, P, C, hd, hPC, ⟨S₀, S₁, -, -, hdS, hS₀, hS₁⟩,
      I₀, I₁, -, -, hIC, hI₀, hI₁⟩
    have hP : P ⊆ M₀.E := hPC ▸ subset_union_left
    have hC : C = M₀.E \ P := by rw [← hPC, union_sdiff_cancel_left hd.le_bot]
    rw [hC] at hIC hI₀ hI₁
    exact ⟨hE, P, hP, ⟨S₀, S₁, hdS, hS₀, hS₁⟩, I₀, I₁, hIC, hI₀, hI₁⟩
  · rintro ⟨hE, P, hP, ⟨S₀, S₁, hdS, hS₀, hS₁⟩, I₀, I₁, hI, hI₀, hI₁⟩
    exact ⟨hE, P, M₀.E \ P, disjoint_sdiff_right, union_sdiff_cancel hP,
      ⟨S₀, S₁, hS₀.subset_ground, hS₁.subset_ground, hdS, hS₀, hS₁⟩,
      I₀, I₁, hI₀.subset_ground, hI₁.subset_ground, hI, hI₀, hI₁⟩

end Matroid
