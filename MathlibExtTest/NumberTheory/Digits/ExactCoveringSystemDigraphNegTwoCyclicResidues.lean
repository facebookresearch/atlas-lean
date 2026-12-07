/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegTwoCyclicResidues

/-! # Tests for cyclic representatives of residue classes with slope −2 -/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphNegTwoCyclicResidues

open MetaMathlibExt Relation

-- The directed cycle 0 → 1 → 2 → 0 gives a representative of all three classes.
example (c : ℤ) :
    ∃ m : ℤ, TransGen (ecsdAdj ![-2, -2] ![1, 4]) m m ∧ m ≡ c [ZMOD |(1 : ℤ) - 4|] := by
  have h01 : ecsdAdj ![-2, -2] ![1, 4] 0 1 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by norm_num))
  have h12 : ecsdAdj ![-2, -2] ![1, 4] 1 2 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))
  have h20 : ecsdAdj ![-2, -2] ![1, 4] 2 0 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))
  have hc := Int.mod_modEq c 3
  have hr : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rw [show |(1 : ℤ) - 4| = 3 by norm_num]
  rcases hr with h | h | h
  · exact ⟨0, (TransGen.single h01 |>.tail h12).tail h20, h ▸ hc⟩
  · exact ⟨1, (TransGen.single h12 |>.tail h20).tail h01, h ▸ hc⟩
  · exact ⟨2, (TransGen.single h20 |>.tail h01).tail h12, h ▸ hc⟩

-- The smallest odd gap also works with neither offset zero: 0 → 1 → 0.
example (c : ℤ) :
    ∃ m : ℤ, TransGen (ecsdAdj ![-2, -2] ![2, 1]) m m ∧ m ≡ c [ZMOD |(2 : ℤ) - 1|] := by
  have h01 : ecsdAdj ![-2, -2] ![2, 1] 0 1 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))
  have h10 : ecsdAdj ![-2, -2] ![2, 1] 1 0 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by norm_num))
  rw [show |(2 : ℤ) - 1| = 1 by norm_num]
  exact ⟨0, (TransGen.single h01).tail h10, Int.modEq_one⟩

-- A client of the public theorem can reverse the offsets and use a negative class input.
example : ∃ m : ℤ, TransGen (ecsdAdj ![-2, -2] ![4, 1]) m m ∧ m ≡ -10 [ZMOD 3] := by
  have h : Odd ((4 : ℤ) - 1) := ⟨1, by norm_num⟩
  simpa using ecsd_neg_two_cyclic_residues 4 1 h (-10)


private theorem two_cycle_vertices :
    TransGen (ecsdAdj ![-2, -2] ![1, 2]) 0 0 ∧ TransGen (ecsdAdj ![-2, -2] ![1, 2]) 1 1 := by
  have h₀₁ : ecsdAdj ![-2, -2] ![1, 2] 0 1 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by norm_num))
  have h₁₀ : ecsdAdj ![-2, -2] ![1, 2] 1 0 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))
  exact ⟨(TransGen.single h₀₁).tail h₁₀, (TransGen.single h₁₀).tail h₀₁⟩

-- Both extreme integers in the positive interval lie on the cycle 0 → 1 → 0.
example :
    (TransGen (ecsdAdj ![-2, -2] ![1, 2]) 0 0 ∧ -(2 - 1 : ℤ) < 3 * 0 ∧ 3 * 0 < (2 * 2 : ℤ)) ∧
    (TransGen (ecsdAdj ![-2, -2] ![1, 2]) 1 1 ∧ -(2 - 1 : ℤ) < 3 * 1 ∧ 3 * 1 < (2 * 2 : ℤ)) :=
  ⟨⟨two_cycle_vertices.1, by norm_num, by norm_num⟩,
    ⟨two_cycle_vertices.2, by norm_num, by norm_num⟩⟩

-- Both extreme integers in the negative interval lie on the cycle -3 → 2 → -3.
example :
    (TransGen (ecsdAdj ![-2, -2] ![1, -4]) (-3) (-3) ∧
      -2 * (|(-4 : ℤ)| + 1) < 3 * (-3) ∧ 3 * (-3) < |(-4 : ℤ)| + 3) ∧
    (TransGen (ecsdAdj ![-2, -2] ![1, -4]) 2 2 ∧
      -2 * (|(-4 : ℤ)| + 1) < 3 * 2 ∧ 3 * 2 < |(-4 : ℤ)| + 3) := by
  have hlow : ecsdAdj ![-2, -2] ![1, -4] (-3) 2 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))
  have hhigh : ecsdAdj ![-2, -2] ![1, -4] 2 (-3) :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by norm_num))
  exact ⟨⟨(TransGen.single hlow).tail hhigh, by norm_num, by norm_num⟩,
    ⟨(TransGen.single hhigh).tail hlow, by norm_num, by norm_num⟩⟩

example : -(2 - 1 : ℤ) < 3 * 1 ∧ 3 * 1 < (2 * 2 : ℤ) :=
  (ecsd_type_three_three_cyclic_bounds 2 ⟨1, rfl⟩ (by decide) 1 two_cycle_vertices.2).1 le_rfl

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphNegTwoCyclicResidues
