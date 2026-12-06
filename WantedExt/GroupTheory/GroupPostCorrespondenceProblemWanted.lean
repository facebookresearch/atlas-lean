/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.GroupPostCorrespondence
public import MathlibExt.GroupTheory.SolubleRightOrderableWordProblemKourovka17Problem28
public import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# Presented inputs for the group Post correspondence problem

Finite word inputs and yes-instances for kernel-based Post correspondence.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GroupPostCorrespondenceProblemWanted

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)
open MathlibExt.GroupTheory.SolubleRightOrderableWordProblemKourovka17Problem28Wanted
  (IsRecursivelyPresented)

universe u

/-- An instance on `Fin n` over `G`, with a recursive presentation of `G`
on finitely many generators and source generator images supplied as signed presentation words. -/
structure PresentedInstance (G : Type u) [Group G] (n : ℕ) where
  numGenerators : ℕ
  presentation : FreeGroup (Fin numGenerators) →* G
  surjective : Function.Surjective presentation
  recursivelyPresented : IsRecursivelyPresented presentation
  leftWords : Fin n → Word numGenerators
  rightWords : Fin n → Word numGenerators

/-- The homomorphism whose generator images are the supplied presentation words. -/
def PresentedInstance.homOfWords {G : Type u} [Group G] {n : ℕ}
    (I : PresentedInstance G n) (words : Fin n → Word I.numGenerators) :
    FreeGroup (Fin n) →* G :=
  FreeGroup.lift fun i => I.presentation (FreeGroup.mk (words i))

/-- **Kernel-based Post correspondence problem for a group.** For a target `G` in the class
`𝔛`, the set of yes-instances on `Fin n` consists exactly of those for which the equalizer
of the two word-specified homomorphisms modulo their common kernel is trivial, equivalently
those with no solution.
A solution has equal, nonidentity images; a nonidentity word in both kernels is excluded.
The presentation map is surjective and its identity-word predicate is recursively enumerable.
The binary problem is `n = 2`; taking `𝔛` to be the predicate that is always true gives
the problem for the fixed group `G`. This specifies the question without asserting that it
is decidable.

Source: L. Ciobanu, A. Levine and A. D. Logan, *Post's correspondence problem for hyperbolic
and virtually nilpotent groups*, Bulletin of the London Mathematical Society 56 (2024),
no. 1, 159–175, <https://doi.org/10.1112/blms.12921>; arXiv:2211.12158v2, §§2–3. -/
public def_wanted postCorrespondenceProblem (𝔛 : ∀ (H : Type u), Group H → Prop)
    (G : Type u) [groupG : Group G] (hG : 𝔛 G groupG) (n : ℕ) :
    {yes : Set (PresentedInstance G n) // ∀ I : PresentedInstance G n,
      let g := I.homOfWords I.leftWords
      let h := I.homOfWords I.rightWords
      (I ∈ yes ↔ Subsingleton (GroupPostCorrespondence.solutionQuotient g h)) ∧
        (I ∈ yes ↔ ¬ GroupPostCorrespondence.HasSolution g h)}

end MathlibExt.GroupTheory.GroupPostCorrespondenceProblemWanted
