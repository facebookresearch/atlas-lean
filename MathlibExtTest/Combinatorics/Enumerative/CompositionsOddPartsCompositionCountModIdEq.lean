/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModIdEq

/-!
# Tests for compositions with `a` colors on a part `a`

Evaluates the four counts with `decide`, and the index set `T(m, n, q)` and the two binomial sums
by hand, at `m = 2`, `q = 1`, `n = 3`, where `T(2, 3, 1) = {0, 2}`, and at `m = 3`, `q = 0`,
`n = 3`, where `T(3, 3, 0) = {0}`, so that both sides of each of the four equalities are computed
without the theorem. The theorem is then instantiated at the first case.

Source: Joshua P. Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6, Theorem 17.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModIdEq

open MetaMathlibExt

-- Linear: `3₁, 3₂, 3₃` and `1 + 1 + 1`. Circular: a single part of size `3` starts at any of
-- the `3` places, giving `9`, and `1 + 1 + 1` adds one more. Odd parts of `6` with `2` or `6`
-- parts: `1 + 5`, `5 + 1`, `3 + 3` and `1 + 1 + 1 + 1 + 1 + 1`.
private theorem counts_two_one_three :
    compositionCountMod id 2 1 3 = 4 ∧ circularCompositionCountMod id 2 1 3 = 10 ∧
      compositionCountMod (setMultiplicity {a | Odd a}) 4 2 6 = 4 ∧
      circularCompositionCountMod (setMultiplicity {a | Odd a}) 4 2 6 = 10 := by
  decide

private theorem compositionIndexSet_two_three_one : compositionIndexSet 2 3 1 = {0, 2} := by
  ext k
  simp only [mem_compositionIndexSet, Set.mem_insert_iff, Set.mem_singleton_iff, Int.ModEq]
  omega

-- `C(5, 0) + C(3, 2) = 4` and `(6/6) C(6, 0) + (6/4) C(4, 2) = 10`.
private theorem sums_two_one_three :
    (∑ᶠ k ∈ compositionIndexSet 2 3 1, (2 * 3 - k - 1).choose k) = 4 ∧
      (∑ᶠ k ∈ compositionIndexSet 2 3 1,
        ((2 * 3 : ℚ) / (2 * 3 - k : ℕ)) * ((2 * 3 - k).choose k : ℚ)) = 10 := by
  rw [compositionIndexSet_two_three_one, finsum_mem_pair (by decide),
    finsum_mem_pair (by decide)]
  constructor
  · decide
  · norm_num [Nat.choose]

example : compositionCountMod id 2 1 3 =
      compositionCountMod (setMultiplicity {a | Odd a}) (2 * 2) (2 * 1) (2 * 3) ∧
    compositionCountMod id 2 1 3 = ∑ᶠ k ∈ compositionIndexSet 2 3 1, (2 * 3 - k - 1).choose k ∧
    circularCompositionCountMod id 2 1 3 =
      circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * 2) (2 * 1) (2 * 3) ∧
    (circularCompositionCountMod id 2 1 3 : ℚ) = ∑ᶠ k ∈ compositionIndexSet 2 3 1,
      ((2 * 3 : ℚ) / (2 * 3 - k : ℕ)) * ((2 * 3 - k).choose k : ℚ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := counts_two_one_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₁]
    exact h₃.symm
  · rw [h₁, sums_two_one_three.1]
  · rw [h₂]
    exact h₄.symm
  · rw [h₂, sums_two_one_three.2]
    norm_num

-- Residue zero: only `1 + 1 + 1`, and only `1 + 1 + 1 + 1 + 1 + 1` among the odd-part
-- compositions of `6`, have a number of parts divisible by the modulus.
private theorem counts_three_zero_three :
    compositionCountMod id 3 0 3 = 1 ∧ circularCompositionCountMod id 3 0 3 = 1 ∧
      compositionCountMod (setMultiplicity {a | Odd a}) 6 0 6 = 1 ∧
      circularCompositionCountMod (setMultiplicity {a | Odd a}) 6 0 6 = 1 := by
  decide

private theorem compositionIndexSet_three_three_zero : compositionIndexSet 3 3 0 = {0} := by
  ext k
  simp only [mem_compositionIndexSet, Set.mem_singleton_iff, Int.ModEq]
  omega

example : (∑ᶠ k ∈ compositionIndexSet 3 3 0, (2 * 3 - k - 1).choose k) = 1 ∧
    (∑ᶠ k ∈ compositionIndexSet 3 3 0,
      ((2 * 3 : ℚ) / (2 * 3 - k : ℕ)) * ((2 * 3 - k).choose k : ℚ)) = 1 := by
  rw [compositionIndexSet_three_three_zero, finsum_mem_singleton, finsum_mem_singleton]
  constructor
  · decide
  · norm_num

-- The theorem at `m = 2`, `q = 1`, `n = 3` gives the odd-part counts from the colored ones.
example : compositionCountMod (setMultiplicity {a | Odd a}) (2 * 2) (2 * 1) (2 * 3) = 4 ∧
    circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * 2) (2 * 1) (2 * 3) = 10 := by
  obtain ⟨⟨h₁, -⟩, h₂, -⟩ :=
    compositionCountMod_id_eq (m := 2) (q := 1) (n := 3) (by decide) (by decide)
  exact ⟨h₁ ▸ counts_two_one_three.1, h₂ ▸ counts_two_one_three.2.1⟩

end MathlibExtTest.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModIdEq
