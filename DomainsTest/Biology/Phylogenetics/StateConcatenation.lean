/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.StateConcatenation

/-!
# Tests for state concatenation and maximum parsimony

Singleton alignments exercise both uniqueness cases of `uniqueMaximumParsimony_union`
(uniqueness for the left and for the right alignment), and
`uniqueMaximumParsimony_union3` derives the three-alignment concatenation corollary by
applying the theorem twice.

## References

* Mareike Fischer, "On the uniqueness of the maximum parsimony tree for data with up to
  two substitutions: an extension of the classic Buneman theorem in phylogenetics",
  arXiv:1808.07098 (2018), Section 3, Lemma 2, https://doi.org/10.48550/arXiv.1808.07098;
  published in Molecular Phylogenetics and Evolution 137 (2019), 127–137,
  https://doi.org/10.1016/j.ympev.2019.03.013.
-/

namespace DomainsTest.Biology.StateConcatenation

open WantedExt.Biology.StateConcatenationWanted
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

open Classical in
example {X S : Type} [Fintype X] (f g : X → S) (hfg : f ≠ g)
    (T : UnrootedBinaryTree X)
    (hA : ∀ U : UnrootedBinaryTree X, alignmentScore {f} T ≤ alignmentScore {f} U)
    (hB : ∀ U : UnrootedBinaryTree X, alignmentScore {g} T ≤ alignmentScore {g} U)
    (hU : ∀ U : UnrootedBinaryTree X,
      alignmentScore {f} U = alignmentScore {f} T → T.Iso U) :
    (∀ U : UnrootedBinaryTree X,
      alignmentScore ({f} ∪ {g}) T ≤ alignmentScore ({f} ∪ {g}) U) ∧
      ∀ U : UnrootedBinaryTree X,
        alignmentScore ({f} ∪ {g}) U = alignmentScore ({f} ∪ {g}) T → T.Iso U := by
  have hdisj : Disjoint ({f} : Finset (X → S)) {g} := Finset.disjoint_singleton.mpr hfg
  exact uniqueMaximumParsimony_union {f} {g} T hdisj hA hB (Or.inl hU)

open Classical in
example {X S : Type} [Fintype X] (f g : X → S) (hfg : f ≠ g)
    (T : UnrootedBinaryTree X)
    (hA : ∀ U : UnrootedBinaryTree X, alignmentScore {f} T ≤ alignmentScore {f} U)
    (hB : ∀ U : UnrootedBinaryTree X, alignmentScore {g} T ≤ alignmentScore {g} U)
    (hU : ∀ U : UnrootedBinaryTree X,
      alignmentScore {g} U = alignmentScore {g} T → T.Iso U) :
    (∀ U : UnrootedBinaryTree X,
      alignmentScore ({f} ∪ {g}) T ≤ alignmentScore ({f} ∪ {g}) U) ∧
      ∀ U : UnrootedBinaryTree X,
        alignmentScore ({f} ∪ {g}) U = alignmentScore ({f} ∪ {g}) T → T.Iso U := by
  have hdisj : Disjoint ({f} : Finset (X → S)) {g} := Finset.disjoint_singleton.mpr hfg
  exact uniqueMaximumParsimony_union {f} {g} T hdisj hA hB (Or.inr hU)

open Classical in
/-- Three pairwise-disjoint alignments with a common maximum parsimony tree, unique for at
least one of them, concatenate to an alignment with the same unique maximum parsimony
tree. -/
theorem uniqueMaximumParsimony_union3 {X S : Type} [Fintype X]
    (A B C : Finset (X → S)) (T : UnrootedBinaryTree X)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : ∀ U : UnrootedBinaryTree X, alignmentScore A T ≤ alignmentScore A U)
    (hB : ∀ U : UnrootedBinaryTree X, alignmentScore B T ≤ alignmentScore B U)
    (hC : ∀ U : UnrootedBinaryTree X, alignmentScore C T ≤ alignmentScore C U)
    (hunique : (∀ U : UnrootedBinaryTree X, alignmentScore A U = alignmentScore A T → T.Iso U) ∨
      (∀ U : UnrootedBinaryTree X, alignmentScore B U = alignmentScore B T → T.Iso U) ∨
      (∀ U : UnrootedBinaryTree X, alignmentScore C U = alignmentScore C T → T.Iso U)) :
    (∀ U : UnrootedBinaryTree X, alignmentScore (A ∪ B ∪ C) T ≤ alignmentScore (A ∪ B ∪ C) U) ∧
      ∀ U : UnrootedBinaryTree X,
        alignmentScore (A ∪ B ∪ C) U = alignmentScore (A ∪ B ∪ C) T → T.Iso U := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hABC' : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  cases hunique with
  | inl hAuniq =>
      cases uniqueMaximumParsimony_union A B T hAB hA hB (Or.inl hAuniq) with
      | intro hABmin hABuniq =>
          exact uniqueMaximumParsimony_union (A ∪ B) C T hABC hABmin hC (Or.inl hABuniq)
  | inr hBCuniq =>
      cases hBCuniq with
      | inl hBuniq =>
          cases uniqueMaximumParsimony_union A B T hAB hA hB (Or.inr hBuniq) with
          | intro hABmin hABuniq =>
              exact uniqueMaximumParsimony_union (A ∪ B) C T hABC hABmin hC (Or.inl hABuniq)
      | inr hCuniq =>
          cases uniqueMaximumParsimony_union B C T hBC hB hC (Or.inr hCuniq) with
          | intro hBCmin hBCuniq =>
              cases uniqueMaximumParsimony_union A (B ∪ C) T hABC' hA hBCmin
                (Or.inr hBCuniq) with
              | intro hmin huniq' =>
                  rw [← Finset.union_assoc] at hmin huniq'
                  exact ⟨hmin, huniq'⟩

end DomainsTest.Biology.StateConcatenation
