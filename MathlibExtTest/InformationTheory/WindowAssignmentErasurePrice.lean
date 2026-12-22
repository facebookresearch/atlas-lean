/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WindowAssignmentErasurePrice
import Mathlib.Tactic

/-! # Erasure price for distinct representatives in time windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan treats corruption at indexed word positions. The assignment
window and the interval-local price for erasures are local. -/

namespace WindowAssignmentErasurePriceTest
open MathlibExt.InformationTheory.WindowAssignmentErasurePrice Finset

example : ¬ recover (fun _ : Fin 3 ↦ 1) (fun _ ↦ 3) {2} := by
  rintro ⟨f,inj,ok⟩
  have sub : univ.image f ⊆ ({1,3} : Finset ℕ) := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have h := ok i; simp only [mem_sdiff,mem_Icc,mem_singleton] at h
    simp only [mem_insert,mem_singleton]; omega
  have cap := card_le_card sub; rw [card_image_of_injective _ inj] at cap; norm_num at cap

end WindowAssignmentErasurePriceTest
