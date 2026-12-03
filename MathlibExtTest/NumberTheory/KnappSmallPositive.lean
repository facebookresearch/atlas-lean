/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KnappSmallPositive
import Mathlib.Tactic.NormNum

/-! # A positive-discriminant bound on the exceptional Fibonacci orbit -/

open MetaMathlibExt

example : ∃ v ∈ fibonacciPairOrbit (1, 1), 5 * knappM 1 0 v.1 v.2 ^ 2 ≤ 1 := by
  simpa using knappM_small_of_pos 1 0 1 1 (by decide) (by decide) (by decide)
    (by simpa using isGibonacciGood_one 1 0)

-- The same orbit actually contains (0,1), where the Knapp value vanishes.
example : (0, 1) ∈ fibonacciPairOrbit (1, 1) ∧ knappM 1 0 0 1 = 0 := by
  refine ⟨⟨1, Or.inr rfl⟩, ?_⟩
  norm_num [knappM]

-- The good fraction 1/3 for (a,b) = (2,1) has discriminant 5. The seed misses the
-- bound; its first backward step (2,1) attains equality with a nonzero Knapp value.
example : (2, 1) ∈ fibonacciPairOrbit (1, 3) ∧ knappM 2 1 1 3 = 4 ∧
    knappM 2 1 2 1 = -1 ∧ 5 * knappM 2 1 2 1 ^ 2 = 5 := by
  refine ⟨⟨1, Or.inr rfl⟩, ?_⟩
  norm_num [knappM]

example : ∃ v ∈ fibonacciPairOrbit (1, 3), 5 * knappM 2 1 v.1 v.2 ^ 2 ≤ 5 := by
  have hgood : IsGibonacciGood 2 1 ((1 : ℚ) / 3) := by
    refine ⟨by norm_num, (3 : ℤ), ?_⟩
    norm_num [gibonacciGeneratingValue]
  simpa using knappM_small_of_pos 2 1 1 3 (by decide) (by decide) (by decide) hgood
