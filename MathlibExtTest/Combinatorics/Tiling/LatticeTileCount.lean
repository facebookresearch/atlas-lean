/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Tiling.LatticeTileCount

open Filter DiscreteTiling
open scoped Topology

namespace MathlibExtTest.Combinatorics.Tiling.LatticeTileCount

private theorem zero_dimension_count (n : ℕ) : latticeTileCount n 0 = 1 :=
  latticeTileCount_zero_dim n

private theorem unit_box_count : latticeTileCount 1 2 = 1 :=
  latticeTileCount_one 2

private theorem zero_side_count : latticeTileCount 0 1 = 0 :=
  latticeTileCount_zero_side Nat.one_pos

-- The square of side two contains the tile counted in the unit box.
private theorem square_side_two_count_pos : 1 ≤ latticeTileCount 2 2 := by
  calc
    1 = latticeTileCount 1 2 := unit_box_count.symm
    _ ≤ latticeTileCount 2 2 := latticeTileCount_mono 2 (by decide : (1 : ℕ) ≤ 2)

-- The gaps between 1, 2 and 4 force any translation covering z + 3 to overlap the tile at z.
private theorem gaps_prevent_tiling :
    ¬ ∃ T : Set ℤ, AddSubgroup.IsComplement T ({1, 2, 4} : Set ℤ) := by
  let S : Set ℤ := {1, 2, 4}
  rintro ⟨T, hT : AddSubgroup.IsComplement T S⟩
  obtain ⟨z, hz⟩ := hT.nonempty_left
  obtain ⟨⟨⟨w, hw⟩, ⟨s, hs⟩⟩, hws⟩ := hT.2 (z + 3)
  change w + s = z + 3 at hws
  have htranslate {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) (he : w + a = z + b) :
      w = z :=
    congrArg (fun p : T × S ↦ p.1.val) (hT.1 (a₁ := (⟨w, hw⟩, ⟨a, ha⟩))
      (a₂ := (⟨z, hz⟩, ⟨b, hb⟩)) he)
  have hcases : s = 1 ∨ s = 2 ∨ s = 4 := by simpa [S] using hs
  rcases hcases with h | h | h
  · have hwz := htranslate (a := 2) (b := 4) (by simp [S]) (by simp [S]) (by omega)
    omega
  · have hwz := htranslate (a := 1) (b := 2) (by simp [S]) (by simp [S]) (by omega)
    omega
  · have hwz := htranslate (a := 2) (b := 1) (by simp [S]) (by simp [S]) (by omega)
    omega

-- Absorb both little-o errors into an explicit exponential estimate in dimension one.
private theorem dimension_one_exponential_bounds :
    ∀ᶠ n : ℕ in atTop,
      ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ ((n : ℝ) / 2) ≤ (latticeTileCount n 1 : ℝ) ∧
      (latticeTileCount n 1 : ℝ) ≤ ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 * (n : ℝ) / 2) := by
  obtain ⟨lower, upper, hlo, hhi, hbounds⟩ :=
    latticeTileCount_rpow_bounds 1 Nat.one_pos
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [hbounds, Asymptotics.isLittleO_iff.mp hlo hhalf,
    Asymptotics.isLittleO_iff.mp hhi hhalf] with n hb hl hu
  simp only [pow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    at hb hl hu
  have hbase : 1 ≤ (3 : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  constructor
  · refine (Real.rpow_le_rpow_of_exponent_le hbase ?_).trans hb.1
    linarith [le_abs_self (lower n)]
  · refine hb.2.trans (Real.rpow_le_rpow_of_exponent_le hbase ?_)
    linarith [le_abs_self (upper n)]

-- Even the lower half of the promoted statement fails in dimension zero.
private theorem dimension_zero_lower_bound_fails :
    ¬ ∃ lower : ℕ → ℝ,
      lower =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℕ)) ∧
      ∀ᶠ n : ℕ in atTop,
        ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ ((n : ℝ) ^ (0 : ℕ) - lower n) ≤
          (latticeTileCount n 0 : ℝ) := by
  rintro ⟨lower, hlo, hbounds⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hbounds, Asymptotics.isLittleO_iff.mp hlo hhalf] with n hb hl
    rw [zero_dimension_count] at hb
    simp only [pow_zero, Nat.cast_one] at hb
    simp only [pow_zero, Real.norm_eq_abs, abs_one, mul_one] at hl
    have hbase : 1 < (3 : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hexp : 0 < 1 - lower n := by linarith [le_abs_self (lower n)]
    exact (not_le_of_gt (Real.one_lt_rpow hbase hexp)) hb
  obtain ⟨_, h⟩ := hfalse.exists
  exact h

end MathlibExtTest.Combinatorics.Tiling.LatticeTileCount
