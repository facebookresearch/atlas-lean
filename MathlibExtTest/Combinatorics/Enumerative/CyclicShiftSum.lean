/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CyclicShiftSum
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.CyclicShiftSumTests

private noncomputable def count (n q : ℕ) (t : ZMod q) := Set.ncard {O : Set (Fin n → ZMod q) |
  ∃ x, ∑ i, x i = t ∧ O = tupleRotationOrbit x ∧ O.ncard = n}

-- Distinct nonzero residues can have different counts over the same cyclic alphabet.
example : count 2 4 1 = 2 ∧ count 2 4 2 = 1 := by
  have h₁ := fullPeriod_shift_orbits_with_sum 2 4 (by decide) (by decide) 1
  have h₂ := fullPeriod_shift_orbits_with_sum 2 4 (by decide) (by decide) 2
  change 4 * 2 * (count 2 4 1 : ℤ) = _ at h₁
  change 4 * 2 * (count 2 4 2 : ℤ) = _ at h₂
  have ds := Nat.prime_two.divisors
  have hm := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have v₁ : (1 : ZMod 4).val = 1 := rfl
  have v₂ : (2 : ZMod 4).val = 2 := rfl
  have a : 4 * 2 * (count 2 4 1 : ℤ) = 16 := h₁.trans (by
    norm_num [ds, Finset.sum_filter, v₁, hm])
  have b : 4 * 2 * (count 2 4 2 : ℤ) = 8 := h₂.trans (by
    norm_num [ds, Finset.sum_filter, v₂, hm])
  omega

-- Four copies of a length-three block over ℤ/6 have sum 2 in 72 cases, never sum 1.
example : Nat.card {w : Fin 3 → ZMod 6 // 4 * ∑ i, w i = 2} = 72 ∧
    Nat.card {w : Fin 3 → ZMod 6 // 4 * ∑ i, w i = 1} = 0 := by
  exact ⟨(natCard_repeated_block_sum 6 4 2 (by decide) 2).trans (by decide),
    (natCard_repeated_block_sum 6 4 2 (by decide) 1).trans (by decide)⟩

end MetaMathlibExt.CyclicShiftSumTests
