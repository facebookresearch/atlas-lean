/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupVarietyShared

open MathlibExt.GroupTheory.GroupVarietyShared
open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)

-- Local finiteness quantifies over the finitely generated groups satisfying the laws.
example (N : Subgroup (FreeGroup ℕ)) :
    IsLocallyFiniteVariety N ↔
      ∀ (G : Type) [Group G], SatisfiesLaws (N : Set (FreeGroup ℕ)) G → Group.FG G → Finite G :=
  Iff.rfl
