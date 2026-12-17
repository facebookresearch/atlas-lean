/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TBRDistanceShared

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X]

-- Restrictions to the empty taxon set always agree.
example (T T' : UnrootedBinaryTree X) : RestrictionsAgree T T' ∅ := by
  simp [RestrictionsAgree]

-- Trees reachable from each other in zero TBR steps are at TBR distance zero.
example (T T' : UnrootedBinaryTree X) (h : TBRReachIn 0 T T') : tbrDist T T' = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le h)
