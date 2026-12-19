/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OrderedDesignLookupBudget
import Mathlib.Tactic

/-! # Ordering seed blocks by lookup cost

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. Vadhan bounds intersections and uses lookup tables for restricted predicates. The ordering criterion for their total table lengths is proved here, not a PRG circuit-size result. -/

open MathlibExt.Combinatorics.OrderedDesignLookupBudget Finset
namespace OrderedDesignLookupBudgetTest

-- Overlap sizes 1,1,0 give lookup costs 2,2,1. The last block can have minimum total
-- load three, not four; budget two fails on the entire three-block subfamily.
private def blocks : Fin 3 → Finset (Fin 2) := ![{0},univ,{1}]
private def w := entries blocks
example : ∃ L : List (Fin 3), L.toFinset = univ ∧ Fits w (fun _ ↦ 3) L := by
  refine ⟨[0,1,2],by decide +kernel,?_⟩; norm_num [Fits,w,entries,blocks]
example : ¬ ∃ L : List (Fin 3), L.toFinset = univ ∧ Fits w (fun _ ↦ 2) L := by
  intro ex; obtain ⟨i,_,hi⟩ := (criterion w _ univ).mp ex univ Subset.rfl univ_nonempty
  have bad : ∀ i : Fin 3, ¬ load w i univ ≤ 2 := by decide +kernel
  exact bad i hi
end OrderedDesignLookupBudgetTest
