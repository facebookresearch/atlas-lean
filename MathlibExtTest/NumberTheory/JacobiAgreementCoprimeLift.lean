/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift

open MetaMathlibExt

-- The input residue has Jacobi symbol `(-1) * (-1) = 1` modulo `5 * 7`.
private theorem three_mem_jacobiOneSet : (3 : ZMod 35) ∈ jacobiOneSet 35 := by
  apply mem_jacobiOneSet_iff.mpr
  refine ⟨(ZMod.isUnit_iff_coprime 3 35).mpr (by decide), ?_⟩
  rw [show (3 : ZMod 35).val = 3 by decide]
  norm_num

-- For `p = p' = 3`, `73` has residue `1` modulo `3` and residue `3` modulo `35`.
example : (3 : ZMod 35) ∈ jacobiOneSet 35 ∧
    (73 : ZMod 105) ∈ jacobiEqSet 105 3 ∧
    ZMod.castHom (by decide : 35 ∣ 105) (ZMod 35) 73 = 3 := by
  refine ⟨three_mem_jacobiOneSet, mem_jacobiEqSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (ZMod.isUnit_iff_coprime 73 105).mpr (by decide)
  · rw [show (73 : ZMod 105).val = 73 by decide]
    calc
      jacobiSym 73 105 = 1 := by norm_num
      _ = jacobiSym 73 3 := by norm_num
  · change ZMod.castHom _ (ZMod 35) ((73 : ℕ) : ZMod 105) = ((3 : ℕ) : ZMod 35)
    rw [map_natCast, ZMod.natCast_eq_natCast_iff']

-- For `p = 3` and `p' = 5`, the lift `38` has both symbols equal to `-1`.
example : (3 : ZMod 35) ∈ jacobiOneSet 35 ∧
    (38 : ZMod 105) ∈ jacobiEqSet 105 5 ∧
    ZMod.castHom (by decide : 35 ∣ 105) (ZMod 35) 38 = 3 := by
  refine ⟨three_mem_jacobiOneSet, mem_jacobiEqSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (ZMod.isUnit_iff_coprime 38 105).mpr (by decide)
  · rw [show (38 : ZMod 105).val = 38 by decide]
    calc
      jacobiSym 38 105 = -1 := by norm_num
      _ = jacobiSym 38 5 := by norm_num
  · change ZMod.castHom _ (ZMod 35) ((38 : ℕ) : ZMod 105) = ((3 : ℕ) : ZMod 35)
    rw [map_natCast, ZMod.natCast_eq_natCast_iff']

-- The lift with residue `1` modulo `3` does not work for `p' = 5`.
example : (73 : ZMod 105) ∉ jacobiEqSet 105 5 := by
  rw [mem_jacobiEqSet_iff]
  rintro ⟨_, h⟩
  rw [show (73 : ZMod 105).val = 73 by decide] at h
  norm_num at h

-- Client check with the same input in the distinct-prime case.
example : ∃ x ∈ jacobiEqSet 105 5, ZMod.castHom (by decide : 35 ∣ 105) (ZMod 35) x = 3 :=
  jacobi_kernel_subset_image_jacobi_eq_legendre 105 3 5 (by decide) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) 3 three_mem_jacobiOneSet
