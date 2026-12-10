/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Card
import MathlibExt.GroupTheory.FiniteRank

/-! Tests for `HasFiniteRank`: every finite group has finite rank, with `r` its order. -/

namespace MathlibExtTest.GroupTheory.FiniteRank

open MathlibExt.GroupTheory.LocallyFiniteSimpleFiniteRankKourovka1Problem23Wanted

example (G : Type) [Group G] [Fintype G] [DecidableEq G] : HasFiniteRank G :=
  ⟨Fintype.card G, fun s => ⟨s, Finset.card_le_univ s, rfl⟩⟩

end MathlibExtTest.GroupTheory.FiniteRank
