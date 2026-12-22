/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.SetTheory.Cardinal.SmallFamilyRegularSourceRank

/-!
# Clients of a source-owned common regular rank

A fixed bound is retained even when the additional source family is empty.
For a whole small family, the same constructed rank bounds every source
and keeps its original regularity and ordinal bottom.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe v uS

namespace Cardinal.SmallFamilyRegularSourceRankTest

variable {S : Type uS} [Small.{v} S]

def pinnedRank (κ : Cardinal.{v}) (b : S → Cardinal.{v}) :=
  SmallFamilyRegularSourceRank.rank
    (fun s : Unit ⊕ S => Sum.elim (fun _ => κ) b s)

example (κ : Cardinal.{v}) (b : S → Cardinal.{v}) :
    κ < (pinnedRank κ b).cardinal ∧
      ∀ s : S, b s < (pinnedRank κ b).cardinal :=
  ⟨(pinnedRank κ b).bound_lt (.inl ()), fun s => (pinnedRank κ b).bound_lt (.inr s)⟩

example (κ : Cardinal.{v}) (b : S → Cardinal.{v}) :
    (pinnedRank κ b).cardinal.IsRegular := (pinnedRank κ b).regular.out

example (κ : Cardinal.{v}) (b : S → Cardinal.{v}) :
    OrderBot (pinnedRank κ b).cardinal.ord.ToType := (pinnedRank κ b).orderBot

example (κ : Cardinal.{0}) :
    κ < (pinnedRank κ (fun s : PEmpty => PEmpty.elim s)).cardinal :=
  (pinnedRank κ (fun s : PEmpty => PEmpty.elim s)).bound_lt (.inl ())

end Cardinal.SmallFamilyRegularSourceRankTest
