/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# State concatenation and maximum parsimony

This module defines the parsimony score of a finite character set (`alignmentScore`) and proves
that concatenation preserves a unique maximum parsimony tree (`uniqueMaximumParsimony_union`):
if character-disjoint finite alignments `A` and `B` on a finite taxon set have a common maximum
parsimony tree `T`, unique for at least one alignment, then `T` is the unique maximum parsimony
tree of `A ∪ B`.

Source: Mareike Fischer, "On the uniqueness of the maximum parsimony tree for data with up to
two substitutions: an extension of the classic Buneman theorem in phylogenetics",
arXiv:1808.07098 (2018), Section 3, Lemma 2, https://doi.org/10.48550/arXiv.1808.07098;
published in Molecular Phylogenetics and Evolution 137 (2019), 127–137,
https://doi.org/10.1016/j.ympev.2019.03.013.
-/

@[expose] public section

namespace WantedExt.Biology.StateConcatenationWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-- The parsimony score of a finite character set: the sum of its character lengths. -/
noncomputable def alignmentScore {X S : Type} (A : Finset (X → S))
    (T : UnrootedBinaryTree X) : ℕ :=
  ∑ f ∈ A, charLength T.G (fun x => (T.label x).val) f

open Classical in
/-- Concatenation preserves a unique maximum parsimony tree: if character-disjoint finite
alignments `A` and `B` on a finite taxon set have a common maximum parsimony tree `T`, unique
for at least one alignment, then `T` is the unique maximum parsimony tree of `A ∪ B`.
Maximum parsimony minimizes `alignmentScore`; uniqueness is up to a graph isomorphism
preserving every taxon's leaf label, among all binary phylogenetic trees on the same taxa.
The state type `S` is arbitrary; `S = Bool` includes the source's binary-character setting.

Source: Mareike Fischer, "On the uniqueness of the maximum parsimony tree for data with up to
two substitutions: an extension of the classic Buneman theorem in phylogenetics",
arXiv:1808.07098 (2018), Section 3, Lemma 2, https://doi.org/10.48550/arXiv.1808.07098;
published in Molecular Phylogenetics and Evolution 137 (2019), 127–137,
https://doi.org/10.1016/j.ympev.2019.03.013. -/
public theorem uniqueMaximumParsimony_union {X S : Type} [Fintype X]
    (A B : Finset (X → S)) (T : UnrootedBinaryTree X) (hdisjoint : Disjoint A B)
    (hA : ∀ U : UnrootedBinaryTree X, alignmentScore A T ≤ alignmentScore A U)
    (hB : ∀ U : UnrootedBinaryTree X, alignmentScore B T ≤ alignmentScore B U)
    (hunique :
      (∀ U : UnrootedBinaryTree X, alignmentScore A U = alignmentScore A T → T.Iso U) ∨
      (∀ U : UnrootedBinaryTree X, alignmentScore B U = alignmentScore B T → T.Iso U)) :
    (∀ U : UnrootedBinaryTree X, alignmentScore (A ∪ B) T ≤ alignmentScore (A ∪ B) U) ∧
      ∀ U : UnrootedBinaryTree X,
        alignmentScore (A ∪ B) U = alignmentScore (A ∪ B) T → T.Iso U
    := by
  have hsplit : ∀ U : UnrootedBinaryTree X,
      alignmentScore (A ∪ B) U = alignmentScore A U + alignmentScore B U := by
    intro U
    unfold alignmentScore
    exact Finset.sum_union hdisjoint
  constructor
  · intro U
    have h1 := hA U
    have h2 := hB U
    rw [hsplit T, hsplit U]
    omega
  · intro U hEq
    have h1 := hA U
    have h2 := hB U
    rw [hsplit T, hsplit U] at hEq
    have hAU : alignmentScore A U = alignmentScore A T := by omega
    have hBU : alignmentScore B U = alignmentScore B T := by omega
    cases hunique with
    | inl h => exact h U hAU
    | inr h => exact h U hBU

end WantedExt.Biology.StateConcatenationWanted
