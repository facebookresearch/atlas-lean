/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CRSetArithmeticProgressionArithmeticProgressionsInt

import Mathlib.Data.Int.Interval

/-!
# Tests for progression parameters in piecewise syndetic integer sets

The residue class one modulo three gives the one-term case (`k = 0`), whose set is
`{p | p.1 % 3 = 1}`, and the three-term case (`k = 2`), whose set is exactly
`{p | p.1 % 3 = 1 ∧ p.2 % 3 = 0}`.

Source: Dibyendu De and Pintu Debnath, *Abundance of Arithmetic Progressions in CR-Sets*,
INTEGERS 25 (2025), Article A4 (arXiv:2211.12372), Theorem 1.
-/

namespace MathlibExtTest.Combinatorics.CRSetArithmeticProgressionArithmeticProgressionsInt

open MetaMathlibExt

private theorem residueClass_piecewiseSyndetic :
    IsAddPiecewiseSyndetic {z : ℤ | z % 3 = 1} := by
  refine ⟨Finset.Ico 0 3, ?_⟩
  intro E
  refine ⟨0, ?_⟩
  intro e _he
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨(1 - e) % 3, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  omega

example : IsAddPiecewiseSyndetic {p : ℤ × ℤ | p.1 % 3 = 1} := by
  simpa using residueClass_piecewiseSyndetic.arithmeticProgressions_int 0

example : IsAddPiecewiseSyndetic {p : ℤ × ℤ | p.1 % 3 = 1 ∧ p.2 % 3 = 0} := by
  have heq : {p : ℤ × ℤ | ∀ (i : ℕ), i ≤ 2 → p.1 + i * p.2 ∈ {z : ℤ | z % 3 = 1}} =
      {p : ℤ × ℤ | p.1 % 3 = 1 ∧ p.2 % 3 = 0} := by
    ext p
    constructor
    · intro h
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      change (p.1 + (0 : ℤ) * p.2) % 3 = 1 at h0
      change (p.1 + (1 : ℤ) * p.2) % 3 = 1 at h1
      change p.1 % 3 = 1 ∧ p.2 % 3 = 0
      constructor <;> omega
    · intro h i hi
      change p.1 % 3 = 1 ∧ p.2 % 3 = 0 at h
      change (p.1 + (i : ℤ) * p.2) % 3 = 1
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
  simpa only [heq] using residueClass_piecewiseSyndetic.arithmeticProgressions_int 2

end MathlibExtTest.Combinatorics.CRSetArithmeticProgressionArithmeticProgressionsInt
