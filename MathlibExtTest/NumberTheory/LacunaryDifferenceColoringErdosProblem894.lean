/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LacunaryDifferenceColoringErdosProblem894

namespace MathlibExt.NumberTheory.LacunaryDifferenceColoringErdosProblem894Wanted

private theorem four_pow_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

-- For powers of four the fixed angle 1/3 lands in the middle half at every scale,
-- including at k = 0 and at the exact growth threshold of four.
example (k : ℕ) : Int.fract ((1 / 3 : ℝ) * ((4 ^ k : ℕ) : ℝ)) = 1 / 3 := by
  have hm := Nat.mod_add_div (4 ^ k) 3
  rw [four_pow_mod_three] at hm
  have hcast : (1 : ℝ) + 3 * (((4 ^ k : ℕ) / 3 : ℕ) : ℝ) = ((4 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hm
  have hsum : (1 / 3 : ℝ) * ((4 ^ k : ℕ) : ℝ) =
      1 / 3 + (((4 ^ k : ℕ) / 3 : ℕ) : ℝ) := by linarith
  have hfloor : ⌊(1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hsum, Int.fract_add_natCast, Int.fract, hfloor, Int.cast_zero, sub_zero]

-- Reduction modulo three gives a concrete finite coloring, without using the existential proof.
example : ∃ col : ℕ → Fin 3, ∀ b k, col (b + 4 ^ k) ≠ col b := by
  refine ⟨fun b => ⟨b % 3, Nat.mod_lt _ (by decide)⟩, fun b k h => ?_⟩
  have he : (b + 4 ^ k) % 3 = b % 3 := congrArg Fin.val h
  have hb := Nat.mod_lt b (by decide : 0 < 3)
  rw [Nat.add_mod, four_pow_mod_three] at he
  omega

example : lacunaryDifferenceColoring := lacunaryDifferenceColoring_holds

end MathlibExt.NumberTheory.LacunaryDifferenceColoringErdosProblem894Wanted
