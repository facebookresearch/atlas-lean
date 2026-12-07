/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexStabilization

open MetaMathlibExt

-- The weight 2 needs a single unit weight to make its first stabilization reflexive.
private theorem first_number : reflexiveStabilizationNumber [2] = 1 := by
  have hmem : 1 ∈ {k : ℕ | IsReflexive (weightedSimplexList (List.replicate k 1 ++ [2]))} :=
    (isReflexive_weightedSimplexList_iff [1, 2] (by decide)).mpr (by decide)
  unfold reflexiveStabilizationNumber
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ fun k hk ↦ ?_)
  by_contra! h
  have h0 : k = 0 := by omega
  subst k
  change IsReflexive (weightedSimplexList [2]) at hk
  have e := (isReflexive_weightedSimplexList_iff [2] (by decide)).mp hk 2 (by decide)
  exact (by decide : ¬ 2 ∣ 1 + [2].sum) e

-- At the first index covered by Theorem 10, the second stabilization has three unit weights.
example : ¬ HasIDP (weightedSimplexList [1, 1, 1, 2]) := by
  have h := higher_reflexive_stabilizations_not_idp [2] (by decide) (by decide) 2 (by decide)
  rw [reflexiveStabilizationAt, first_number] at h
  exact h
