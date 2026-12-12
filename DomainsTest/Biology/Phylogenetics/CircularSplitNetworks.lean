/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CircularSplitModuli
import Mathlib.Tactic.NormNum

/-! Regression checks for three and four taxa, internal splits, and twists. -/

namespace DomainsTest.Biology.Phylogenetics.CircularSplitNetworks

open Domains.Biology.Phylogenetics.CircularSplitNetworks
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

example : Nat.card (InternalSplit 3) = 3 := by
  rw [card_internalSplit 3 (by decide)]
  norm_num [splitCount]

example : Nat.card (edges 3) = 3 := by
  rw [card_link_edges 3 (by decide)]
  decide

example : link 2 = ∅ := cone_three_and_link_empty.2

private def s : InternalSplit 3 := ⟨{1, 2}, by unfold IsThick; decide⟩
private def t : InternalSplit 3 := ⟨{1, 3}, by unfold IsThick; decide⟩

example : ({s, t} : Finset (InternalSplit 3)) ∈ edges 3 :=
  pair_splits_circular s t (by decide)

example : window (Equiv.refl (Fin 4)) 1 2 = {1, 2} := by decide

example : reflectWindow (1 : Fin 4) 2 1 = 2 := by decide

example : reflectWindow (1 : Fin 4) 2 0 = 0 := by decide

end DomainsTest.Biology.Phylogenetics.CircularSplitNetworks
