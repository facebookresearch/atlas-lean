/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.ThreeBitLookback

/-! # Guesses surviving after an overlapping pair of marked input bits -/

namespace CSLibExtTest.ThreeBitLookback

open LookbackBit

-- Newest and oldest slots contain ones in 101. The intermediate guess is no longer live.
example : let S := (guess 2).eval [true,false,true]
    none ∈ S ∧ some 0 ∈ S ∧ some 1 ∉ S ∧ some 2 ∈ S := by
  obtain ⟨_,hwait,hbits,_⟩ := correspondence 2 [true,false,true]
  exact ⟨hwait,(hbits 0).mpr rfl,fun h => (by decide : false ≠ true) ((hbits 1).mp h),
    (hbits 2).mpr rfl⟩

-- Padding is only on the missing (old) side. A single one is too short; two zeros after it
-- make the guess succeed, and a third zero makes that same guess expire.
example : [true] ∉ (guess 2).accepts ∧ [true,false,false] ∈ (guess 2).accepts ∧
    [true,false,false,false] ∉ (guess 2).accepts := by
  simp only [(correspondence 2 _).2.2.2, DFA.mem_accepts]
  change ¬ false = true ∧ true = true ∧ ¬ false = true
  decide

example {σ : Type*} [Fintype σ] (D : DFA Bool σ) (h : D.accepts = (guess 2).accepts) :
    8 ≤ Fintype.card σ ∧ Fintype.card (Option (Fin 3)) = 4 :=
  ⟨(state_comparison 2 D h).1,(state_comparison 2 D h).2.2⟩

-- Width one simply tests the most recent bit.
example : [false,true] ∈ (guess 0).accepts := (correspondence 0 _).2.2.2.mpr rfl

end CSLibExtTest.ThreeBitLookback
