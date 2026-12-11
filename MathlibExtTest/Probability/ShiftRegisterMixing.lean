/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ShiftRegisterMixing
import Mathlib.Tactic

/-! # Eight binary registers: spread before singular contraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.1, Definition 4.7 and Lemma 4.8, pp. 85–86, concern support
and collision. These directed register examples and exact threshold values are computed here. -/

open Finset Matrix MathlibExt.Probability.ShiftRegister MathlibExt.Combinatorics.SpectralExpander

private abbrev zeroWord : Fin 3 → Bool := ![false, false, false]
private abbrev oneEnd : Fin 3 → Bool := ![false, false, true]
private noncomputable abbrev P := kernel Bool 3

example : P zeroWord oneEnd = 1 / 2 ∧ P oneEnd zeroWord = 0 := by
  have e := row_law Bool zeroWord oneEnd 1
  have h := row_law Bool oneEnd zeroWord 1
  have yes : oneEnd ∈ cylinder Bool zeroWord 1 := by decide +kernel
  have no : zeroWord ∉ cylinder Bool oneEnd 1 := by decide +kernel
  constructor <;> first | simpa [yes] using e | simpa [no] using h

example : (cylinder Bool zeroWord 2).card = 4 ∧
    (∑ y, ((P ^ 2) zeroWord y) ^ 2) = 1 / 4 ∧ (∑ y, |(P ^ 2) zeroWord y - 1 / 8|) / 2 = 1 / 2 := by
  exact ⟨by decide +kernel, by convert profiles Bool zeroWord 2 using 1 <;> norm_num⟩

example : IsLeast {l : ℝ | 0 ≤ l ∧ IsSpectralBound (P ^ 2) l} 1 ∧
    IsLeast {l : ℝ | 0 ≤ l ∧ IsSpectralBound (P ^ 3) l} 0 := by
  exact ⟨by simpa using optimal Bool 3 2, by simpa using optimal Bool 3 3⟩

example (x y : Fin 3 → Bool) : (P ^ 5) x y = 1 / 8 := by
  have h : y ∈ cylinder Bool x 5 := (support Bool x y 5).1.mpr fun i hi ↦ by omega
  norm_num [row_law, h]
