/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Interval.Set.Nat
import MathlibExt.Combinatorics.Additive.PowersOfTwoComplement

open MathlibExt.Combinatorics.Additive.PowersOfTwoComplement
open MathlibExt.NumberTheory.PowersOfTwoAdditiveComplementErdosProblem221Wanted

-- Identify the actual complement's first slice with a finite residue-class calculation.
example : (ruzsaSet ∩ Set.Icc 1 32).ncard = 12 := by
  let points := (Finset.Icc 5 32).filter (fun a => a % 5 = 0 ∨ a % 5 = 1)
  have hslice : ruzsaSet ∩ Set.Icc 1 32 = (points : Set ℕ) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, points,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨ha, -, h32⟩
      obtain ⟨h5, hm⟩ := (mem_ruzsaSet_iff_of_lt (h32.trans_lt (by decide))).mp ha
      exact ⟨⟨h5, h32⟩, hm⟩
    · rintro ⟨⟨h5, h32⟩, hm⟩
      exact ⟨(mem_ruzsaSet_iff_of_lt (h32.trans_lt (by decide))).mpr ⟨h5, hm⟩,
        by omega, h32⟩
  rw [hslice, Set.ncard_coe_finset]
  decide

-- Check representations with actual members, one in each residue class.
example : 32 = 2 ^ 1 + 30 ∧ 30 ∈ ruzsaSet ∧ 30 % 5 = 0 := by
  exact ⟨by decide, (mem_ruzsaSet_iff_of_lt (by decide)).mpr (by decide), by decide⟩

example : 35 = 2 ^ 2 + 31 ∧ 31 ∈ ruzsaSet ∧ 31 % 5 = 1 := by
  exact ⟨by decide, (mem_ruzsaSet_iff_of_lt (by decide)).mpr (by decide), by decide⟩

example : thinComplementOfPowersOfTwo := thinComplementOfPowersOfTwo_holds
