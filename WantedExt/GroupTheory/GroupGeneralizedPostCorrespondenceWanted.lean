/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondence
public import MathlibExt.GroupTheory.WordProblemSolvableShared
public import MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceGpcpLinearTimeEquivalentRestricted

/-!
# Generalized Post correspondence for a finitely generated group

Bounded restrictions. Signed-word inputs and normalization by fixed group-word templates are
defined in
`MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceGpcpLinearTimeEquivalentRestricted`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceWanted

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

/-- GPCP with at most `n` pairs; positivity is built into `Instance`. -/
def gpcpAtMost {G : Type*} [Group G] {k : ℕ} (A : Fin k → G)
    (n : ℕ) (i : Instance k) : Prop :=
  pairCount i ≤ n ∧ gpcp A i

end MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceWanted
