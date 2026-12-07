/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesF1CubeThreeDissection

/-!
# Coefficient tests for the three-dissection of the cube of Euler's product

Independent calculations in degrees one, two, and three check all three residue classes.
The shifted correction terms contribute `-3` in degree one and `4` in degree three.

## References

* S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility Properties for
  Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 2, eq. (41).
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OvercubicPartitionTriplesF1CubeThreeDissection

local notation "𝔣" => qEulerProduct

private lemma cube_low_coefficients :
    coeff 1 (𝔣 1 ^ 3) = -3 ∧ coeff 2 (𝔣 1 ^ 3) = 0 ∧ coeff 3 (𝔣 1 ^ 3) = 5 := by
  have h0 := coeff_pentagonalSeries_pentagonal ℤ (0 : ℤ)
  norm_num [pentagonal_def] at h0
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, qEulerProduct_one, h0, coeff_pentagonalSeries_one,
      coeff_pentagonalSeries_two, coeff_pentagonalSeries_three]

example : coeff 1 (𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) = -3 := by
  have h0 : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one]
    exact constantCoeff_qEulerProduct (le_refl 1)
  norm_num [pow_succ, coeff_one_mul, constantCoeff_qEulerProduct, h0,
    qEulerProduct_eq_expand, coeff_expand, coeff_pentagonalSeries_one]

example : coeff 2 (𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) = 0 := by
  have h0 := coeff_pentagonalSeries_pentagonal ℤ (0 : ℤ)
  norm_num [pentagonal_def] at h0
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, qEulerProduct_eq_expand, coeff_expand, h0,
    coeff_pentagonalSeries_one, coeff_pentagonalSeries_two]

example : coeff 3 (𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) = 4 := by
  obtain ⟨h1, h2, h3⟩ := cube_low_coefficients
  have he (k r : ℕ) (hk : k ≠ 0) :
      𝔣 k ^ r = expand k hk (pentagonalSeries ℤ ^ r) := by
    rw [qEulerProduct_eq_expand k hk]
    exact (map_pow (expand k hk) (pentagonalSeries ℤ) r).symm
  rw [qEulerProduct_eq_expand 3 (by decide), he 6 2 (by decide),
    he 9 3 (by decide), he 18 3 (by decide)]
  have h0 : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one]
    exact constantCoeff_qEulerProduct (le_refl 1)
  norm_num only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, ite_true, ite_false, coeff_expand,
    coeff_zero_eq_constantCoeff,
    constantCoeff_expand, map_pow (constantCoeff : ℤ⟦X⟧ →+* ℤ), h0,
    constantCoeff_qEulerProduct, coeff_pentagonalSeries_one, h1, h2, h3]

example : coeff 1 (-3 * X * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3) = -3 := by
  let F : ℤ⟦X⟧ := -3 * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3
  have h : -3 * X * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3 = X ^ 1 * F := by
    dsimp [F]
    ring
  rw [h, coeff_X_pow_mul F 1 0, coeff_zero_eq_constantCoeff]
  norm_num [F, constantCoeff_qEulerProduct, map_ofNat]

example : coeff 3 (4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9) = 4 := by
  let F : ℤ⟦X⟧ := 4 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9
  have h : 4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9 = X ^ 3 * F := by
    dsimp [F]
    ring
  rw [h, coeff_X_pow_mul F 3 0, coeff_zero_eq_constantCoeff]
  norm_num [F, constantCoeff_qEulerProduct, map_ofNat]

example : coeff 9 (𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) =
    coeff 9 (𝔣 6 ^ 3 * 𝔣 9 ^ 9 + 4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9 -
      3 * X * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3) :=
  congrArg (coeff 9) f1_cube_three_dissection

end OvercubicPartitionTriplesF1CubeThreeDissection
end MathlibExtTest.Combinatorics.Enumerative.Partition
