/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Words.ThueMorseQuartoFactors

open InfiniteWord MetaMathlibExt

-- Both words have exactly the empty factor at length zero, so there are no new factors.
example : wordFactorComplexity thueMorseQuarto 0 = 1 ∧ wordFactorComplexity thueMorse 0 = 1 ∧
    (factorSet thueMorseQuarto 0 \ factorSet thueMorse 0).ncard = 0 := by
  refine ⟨wordFactorComplexity_zero _, wordFactorComplexity_zero _, ?_⟩
  have h : factorSet thueMorseQuarto 0 ⊆ factorSet thueMorse 0 := by
    intro v _
    exact mem_factorSet.mpr ⟨0, funext fun i => Fin.elim0 i⟩
  rw [Set.sdiff_eq_empty.mpr h, Set.ncard_empty]

-- The prefix 0110 of Thue–Morse occurs at position 24 of Quarto (two new leading ones).
-- Compute the two occurrences independently from the public XOR formula and Quarto recurrence.
example : factor thueMorse 4 0 = ![false, true, true, false] ∧
    factor thueMorseQuarto 4 24 = ![false, true, true, false] := by
  have hprefix : [thueMorseQuarto 0, thueMorseQuarto 1, thueMorseQuarto 2, thueMorseQuarto 3] =
      [false, true, false, true] := by
    simpa [List.range_succ, List.take_succ_cons] using
      congrArg (List.take 4) thueMorseQuarto_small
  have hbits : thueMorseQuarto 0 = false ∧ thueMorseQuarto 1 = true ∧
      thueMorseQuarto 2 = false ∧ thueMorseQuarto 3 = true := by simpa using hprefix
  obtain ⟨h0, h1, h2, h3⟩ := hbits
  have h6 : thueMorseQuarto 6 = false := by
    simpa [h2] using (thueMorseQuarto_rec 1).2.2.1
  have h12 : thueMorseQuarto 12 = true := by
    simpa [h3] using (thueMorseQuarto_rec 3).1 (by decide)
  constructor
  · ext i
    fin_cases i <;> simp only [factor_apply, Nat.zero_add]
    · simpa [show Nat.log 2 0 % 2 = 0 by decide] using (thueMorseQuarto_eq_xor 0).symm.trans h0
    · simpa [show Nat.log 2 1 % 2 = 0 by decide] using (thueMorseQuarto_eq_xor 1).symm.trans h1
    · simpa [show Nat.log 2 2 % 2 = 1 by decide] using (thueMorseQuarto_eq_xor 2).symm.trans h2
    · simpa [show Nat.log 2 3 % 2 = 1 by decide] using (thueMorseQuarto_eq_xor 3).symm.trans h3
  · obtain ⟨h24, h25, h26, h27⟩ := thueMorseQuarto_rec 6
    ext i
    fin_cases i
    · simpa [h6] using h24 (by decide)
    · simpa [h6] using h25 (by decide)
    · simpa [h12] using h26
    · simpa [h12] using h27

example : wordFactorComplexity thueMorseQuarto 4 = wordFactorComplexity thueMorse 4 +
    (factorSet thueMorseQuarto 4 \ factorSet thueMorse 4).ncard :=
  thueMorseQuarto_complexity_eq 4
