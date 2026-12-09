/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.KKL.SharpThresholdWire

@[expose] public section

/-!
# The two-point inequality fails at `p = 9/10`

`PBiasedHCLib (9/10)` is false (witness `u = 1, v = 0, ρ = 1/2`), so the remaining goal
`∀ p ∈ Ioo (1/2) q, PBiasedHCLib p` fails for every `q > 9/10`. The file also checks the
decoupled/coupled comparison at the witness. This is the formal witness for the
closure of the window form of the two-point route: `PBiasedHCLib p` in fact fails for
every `p` with `1/2 < p < 1` (informal cubic-term argument in the `HCTensorLib`
module documentation; the formal refutation here is only at `p = 9/10`), so
no nonempty window can be discharged through `PBiasedHCLib` (any window with
`q > 1/2` contains a `p` with `1/2 < p < min q 1`), and the window route was
removed from `HCTensorLib`.

## Main results

* `dtpc_pbiasedHCLib_nine_tenths_false`: `¬ PBiasedHCLib (9/10)`.
* `dtpc_remainingGoal_false`: `¬ stw_RemainingGoal q` for `q > 9/10`.
* `dtpc_coupled_true_at_witness`: the coupled comparison holds at the witness.
-/


open scoped BigOperators
open Real Set

namespace StatMech.Probability

theorem dtpc_witness_lhs :
    ((1 - (9 / 10 : ℝ)) * 1 + (9 / 10) * 0) ^ 2
        + (1 / 2 : ℝ) ^ 2 * ((9 / 10) * (1 - 9 / 10)) * (1 - 0) ^ 2 = 13 / 400 := by
  norm_num

theorem dtpc_witness_rhs :
    ((1 - (9 / 10 : ℝ)) * |(1 : ℝ)| ^ (1 + (1 / 2 : ℝ) ^ 2)
          + (9 / 10) * |(0 : ℝ)| ^ (1 + (1 / 2 : ℝ) ^ 2)) ^ (2 / (1 + (1 / 2 : ℝ) ^ 2))
      = ((1 : ℝ) / 10) ^ ((8 : ℝ) / 5) := by
  have hq : (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
  rw [hq]
  rw [show |(1 : ℝ)| = 1 by norm_num, show |(0 : ℝ)| = 0 by norm_num]
  rw [Real.one_rpow, Real.zero_rpow (by norm_num : (5 : ℝ) / 4 ≠ 0)]
  rw [show (2 : ℝ) / (5 / 4) = 8 / 5 by norm_num]
  norm_num

/-- The witness value `(1/10)^(8/5)` is the real fifth root of `1/100000000`. -/
private lemma dtpc_witness_rhs_eq_fifth_root :
    ((1 : ℝ) / 10) ^ ((8 : ℝ) / 5) = ((1 : ℝ) / 100000000) ^ (5 : ℝ)⁻¹ := by
  rw [show (8 : ℝ) / 5 = ((8 : ℕ) : ℝ) * (5 : ℝ)⁻¹ by norm_num,
    Real.rpow_natCast_mul (by norm_num)]
  norm_num

theorem dtpc_witness_rhs_lt_lhs : ((1 : ℝ) / 10) ^ ((8 : ℝ) / 5) < 13 / 400 := by
  rw [dtpc_witness_rhs_eq_fifth_root, Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- The two-point hypercontractive inequality fails at `p = 9/10`: the constants
in `PBiasedHCLib` do not hold there. -/
theorem dtpc_pbiasedHCLib_nine_tenths_false : ¬ PBiasedHCLib (9 / 10) := by
  intro H
  have h := H (1 / 2) (by norm_num) (by norm_num) 1 0
  rw [dtpc_witness_rhs] at h
  rw [dtpc_witness_lhs] at h
  exact absurd h (not_le.mpr dtpc_witness_rhs_lt_lhs)

theorem dtpc_remainingGoal_false {q : ℝ} (hq : (9 : ℝ) / 10 < q) :
    ¬ stw_RemainingGoal q := by
  intro H
  have hmem : (9 / 10 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) q := ⟨by norm_num, hq⟩
  exact dtpc_pbiasedHCLib_nine_tenths_false (H (9 / 10) hmem)

theorem dtpc_coupled_true_at_witness :
    ((1 - (9 / 10 : ℝ)) * 1 + (9 / 10) * 0) ^ 2
        + (1 / 2 : ℝ) ^ 2 * (2 * (9 / 10) * (1 - 9 / 10)) ^ 2 * (1 - 0) ^ 2
      ≤ ((1 : ℝ) / 10) ^ ((8 : ℝ) / 5) := by
  have hcoupled_lhs : ((1 - (9 / 10 : ℝ)) * 1 + (9 / 10) * 0) ^ 2
        + (1 / 2 : ℝ) ^ 2 * (2 * (9 / 10) * (1 - 9 / 10)) ^ 2 * (1 - 0) ^ 2 = 181 / 10000 := by
    norm_num
  rw [hcoupled_lhs, dtpc_witness_rhs_eq_fifth_root,
    Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end StatMech.Probability
