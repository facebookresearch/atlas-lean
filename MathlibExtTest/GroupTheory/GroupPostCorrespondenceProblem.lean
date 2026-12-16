/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GroupPostCorrespondenceProblem

/-! # Tests for presented inputs of the group Post correspondence problem -/

namespace MathlibExt.GroupTheory.GroupPostCorrespondenceProblem

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

universe u

variable {G : Type u} [Group G] {n : ℕ}

-- A yes-instance is exactly one with no solution, for any class and any target in it.
example (𝔛 : ∀ (H : Type u), Group H → Prop) (hG : 𝔛 G inferInstance)
    (I : PresentedInstance G n) :
    I ∈ (postCorrespondenceProblem 𝔛 G hG n).1 ↔
      ¬ GroupPostCorrespondence.HasSolution (I.homOfWords I.leftWords)
        (I.homOfWords I.rightWords) :=
  Iff.rfl

-- The same set is the set of instances whose solution quotient is trivial.
example (𝔛 : ∀ (H : Type u), Group H → Prop) (hG : 𝔛 G inferInstance)
    (I : PresentedInstance G n) :
    I ∈ (postCorrespondenceProblem 𝔛 G hG n).1 ↔
      Subsingleton (GroupPostCorrespondence.solutionQuotient (I.homOfWords I.leftWords)
        (I.homOfWords I.rightWords)) :=
  ((postCorrespondenceProblem 𝔛 G hG n).2 I).1

-- Equal word lists give equal maps, so a source generator with a nonidentity value is a
-- solution and the instance is a no-instance.
example (𝔛 : ∀ (H : Type u), Group H → Prop) (hG : 𝔛 G inferInstance)
    (I : PresentedInstance G 2) (heq : I.leftWords = I.rightWords)
    (hne : I.homOfWords I.leftWords (FreeGroup.of 0) ≠ 1) :
    I ∉ (postCorrespondenceProblem 𝔛 G hG 2).1 := by
  intro hI
  apply hI
  exact ⟨FreeGroup.of 0, by rw [heq], hne⟩

end MathlibExt.GroupTheory.GroupPostCorrespondenceProblem
