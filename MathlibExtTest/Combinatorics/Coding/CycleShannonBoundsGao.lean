/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsGao
import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleSevenLowerBound

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

-- Gao's forty-block code is strictly larger than twenty independent copies of a
-- 134753-word length-ten code, and strictly smaller than the BPZ forty-block code.
example : ∃ A : Finset (Fin 200 → ZMod 7), IsCycleCode 7 A ∧
    134753 ^ 20 < A.card ∧ A.card < bpzC7Pi40.code.toNat := by
  obtain ⟨A, hA, hcard⟩ := gao2026Construction
  refine ⟨A, hA, ?_⟩
  rw [hcard]
  decide +kernel

-- Taking the exact roots, rather than reading a rounded decimal, gives a strict
-- improvement on the length-ten rate as a lower bound for the capacity.
example : ENNReal.rpow 134753 ((10 : ℝ)⁻¹) < shannonCapacityCycle 7 := by
  apply lt_of_lt_of_le _ gao2026LowerBound
  calc
    (134753 : ENNReal) ^ ((10 : ℝ)⁻¹) =
        ((134753 : ENNReal) ^ (20 : ℕ)) ^ ((200 : ℝ)⁻¹) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ < _ := ENNReal.rpow_lt_rpow (by exact_mod_cast (by decide : 134753 ^ 20 < gao2026M40))
      (by norm_num)
