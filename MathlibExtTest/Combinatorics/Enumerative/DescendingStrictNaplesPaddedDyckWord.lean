/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DescendingNaplesPaddedDyckWord

namespace MetaMathlibExt

open DyckStep

-- The binomial formula independently gives one strictly 1-Naples preference for two cars.
example : descendingStrictNaplesCount 2 1 = 1 := by
  have h := (descendingNaplesCount_eq_choose (n := 2) (k := 1) (by decide) (by decide)).2
  have h' : (descendingStrictNaplesCount 2 1 : ℚ) = 1 := h.trans (by decide +kernel)
  exact_mod_cast h'

-- Enumerate the semilength-three words by Mathlib's Fintype, testing every interior position.
-- Of the words with final Down-Down, only UDUUDD returns early (after its second step).
private theorem early_return_count : (Finset.univ.filter
    fun p : {p : DyckWord // p.semilength = 3} =>
      [U] <+: p.1.toList ∧ [D, D] <:+ p.1.toList ∧
        ∃ j : Fin 6, 0 < j.val ∧ (p.1.toList.take j.val).count U =
          (p.1.toList.take j.val).count D).card = 1 := by
  decide +kernel

open Classical in
example : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = 3} =>
    [U] <+: p.1.toList ∧ [D, D] <:+ p.1.toList ∧
      ∃ j < 6, 0 < j ∧ dyckStepHeight p.1.toList j = 0).card = 1 := by
  rw [← early_return_count]
  apply congrArg Finset.card
  apply (config := { synthAssignedInstances := false }) Finset.filter_congr
  intro p _
  simp only [dyckStepHeight_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, hj, hj0, hh⟩
    refine ⟨⟨j, hj⟩, hj0, ?_⟩
    dsimp only [Fin.val_mk]
    omega
  · rintro ⟨j, hj0, hh⟩
    exact ⟨j.val, j.isLt, hj0, by omega⟩

open Classical in
example : descendingStrictNaplesCount 2 1 = (Finset.univ.filter
    fun p : {p : DyckWord // p.semilength = 2 + 1} =>
      List.replicate 1 U <+: p.1.toList ∧ List.replicate (1 + 1) D <:+ p.1.toList ∧
        ∃ j < 2 * (2 + 1), 0 < j ∧ dyckStepHeight p.1.toList j = 0).card :=
  descendingStrictNaplesCount_eq_card_dyckPath (n := 2) (k := 1) (by decide) (by decide)

end MetaMathlibExt
