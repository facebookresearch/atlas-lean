/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts

/-! # Tests for the cosine formula for unrestricted linear compositions -/

namespace MathlibExtTest.CompositionsOddParts

open MetaMathlibExt

-- Of the compositions of 4, exactly the three placements of the part 2 have three parts.
example : compositionCountMod (setMultiplicity Set.univ) 3 0 4 = 3 := by
  rw [compositionCountMod_univ_succ_eq_sum_choose (r := 3) (by decide)]
  decide

-- For modulus four and residue zero, the only composition of 4 counted is 1+1+1+1.
example : compositionCountMod (setMultiplicity Set.univ) 4 0 4 = 1 := by
  rw [compositionCountMod_univ_succ_eq_sum_choose (r := 3) (by decide)]
  decide

-- Modulus one counts all eight ways to cut the three gaps between the four units.
example : compositionCountMod (setMultiplicity Set.univ) 1 0 4 = 8 := by
  rw [compositionCountMod_univ_succ_eq_sum_choose (r := 3) (by decide)]
  decide

-- The only composition of 1 is the one-part composition. This also checks both residues
-- when modulus two gives a counterexample to the formula without its size hypothesis.
example : compositionCountMod (setMultiplicity Set.univ) 3 1 1 = 1 ∧
    compositionCountMod (setMultiplicity Set.univ) 2 0 1 = 0 := by
  constructor <;> rw [compositionCountMod_univ_succ_eq_sum_choose (r := 0) (by decide)] <;> decide

-- Evaluate the single pair of nonzero frequencies; the phase is 5π/3, not π/3 by definition.
example : (compositionCountMod (setMultiplicity Set.univ) 3 0 4 : ℝ) = 3 := by
  rw [compositionCountMod_univ_eq_cos_sum (m := 3) (q := 0) (n := 4)
    (by decide) (Or.inl (by decide)),
    show Finset.Icc 1 ((3 - 1) / 2) = {1} by decide, Finset.sum_singleton]
  rw [show Real.pi * ((1 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) + 1 - 2 * ((0 : ℕ) : ℝ)) /
      ((3 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_two_pi_sub]
  norm_num [Real.cos_pi_div_three]

-- At the odd-modulus size-one boundary the pair of nonzero frequencies must still contribute.
example : (compositionCountMod (setMultiplicity Set.univ) 3 1 1 : ℝ) = 1 := by
  rw [compositionCountMod_univ_eq_cos_sum (m := 3) (q := 1) (n := 1)
    (by decide) (Or.inr ⟨by decide, ⟨1, rfl⟩⟩),
    show Finset.Icc 1 ((3 - 1) / 2) = {1} by decide, Finset.sum_singleton]
  norm_num

-- When m = 2, the midpoint contributes zero for n ≥ 2 and no pair remains.
example : (compositionCountMod (setMultiplicity Set.univ) 2 0 2 : ℝ) = 1 := by
  rw [compositionCountMod_univ_eq_cos_sum (m := 2) (q := 0) (n := 2)
    (by decide) (Or.inl (by decide)),
    show Finset.Icc 1 ((2 - 1) / 2) = ∅ by decide, Finset.sum_empty]
  norm_num

end MathlibExtTest.CompositionsOddParts
