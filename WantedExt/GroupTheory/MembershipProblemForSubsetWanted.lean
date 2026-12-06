/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# Membership in a fixed subset of a finitely generated group
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MembershipProblemForSubsetWanted

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word WordProblemSolvable)

/-- The membership question for a fixed subset `S`, with a signed word as its input.
The letters of `Word n` are generators tagged by `true` or formal inverses tagged by `false`.
When `φ` is surjective, these generators generate the ambient group. -/
def membershipProblem {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) (S : Set G) (w : Word n) : Prop :=
  φ (FreeGroup.mk w) ∈ S

/-- The membership problem for a fixed subset is decidable when a multi-stack Turing machine
computes its word predicate. Equivalently, that predicate is `ComputablePred`, by
`Cslib.Decidability.tm2Decidable_iff_computablePred`. The subset is not an algorithm input. -/
def MembershipProblemDecidable {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) (S : Set G) : Prop :=
  Cslib.Decidability.TM2Decidable (membershipProblem φ S)

/-- The fixed-subset membership problem is undecidable when it is not decidable. -/
def MembershipProblemUndecidable {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) (S : Set G) : Prop :=
  ¬ MembershipProblemDecidable φ S

/-- Membership in the identity singleton recovers the shared word-problem predicate. -/
theorem membershipProblemDecidable_singleton_one {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) :
    MembershipProblemDecidable φ {1} ↔ WordProblemSolvable φ := by
  exact Cslib.Decidability.tm2Decidable_iff_computablePred

/-- Decidability of membership in a fixed subset of a finitely generated group is independent
of the finite generating alphabet. Signed words can be effectively rewritten between the two
alphabets using `exists_computable_word_translation`.

For `S = {1}` this is the word problem. For a fixed finite `t : Finset G`, taking `S` to be
`(Subgroup.closure (t : Set G) : Set G)` gives the generalized word problem for that subgroup.
No decidability assertion for an arbitrary subset is made.

Source: R. D. Gray, *Undecidability of the word problem for one-relator inverse monoids via
right-angled Artin subgroups of one-relator groups*, Inventiones Mathematicae 219 (2020),
no. 3, 987–1008; DOI 10.1007/s00222-019-00920-2; arXiv:1902.03822v3, Section 2, definitions
preceding Theorem 2.4. -/
public theorem_wanted membershipProblemDecidable_iff_of_surjective
    {G : Type*} [Group G] {m n : ℕ}
    (φ : FreeGroup (Fin m) →* G) (ψ : FreeGroup (Fin n) →* G) (S : Set G)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    MembershipProblemDecidable φ S ↔ MembershipProblemDecidable ψ S

end MathlibExt.GroupTheory.MembershipProblemForSubsetWanted
