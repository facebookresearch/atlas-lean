/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.InteriorPrincipalValue

open Set Filter Topology MeasureTheory Real intervalIntegral

-- An endpoint does not qualify as an interior singularity, even for the zero integrand.
example : ¬ HasInteriorPrincipalValue (fun _ => 0) 0 0 1 0 := fun h => lt_irrefl _ h.1

example : HasInteriorPrincipalValue (fun x => x⁻¹) (-1) 0 1 0 :=
  principalValue_inv_and_doubled_cut.1

-- The asymmetric truncations cannot converge to that same principal value.
example : ¬ Tendsto (fun ε : ℝ => (∫ x in (-1 : ℝ)..(-ε), x⁻¹) + ∫ x in (2 * ε)..1, x⁻¹)
    (𝓝[>] 0) (𝓝 0) := fun h => principalValue_inv_and_doubled_cut.2.2
      (tendsto_nhds_unique principalValue_inv_and_doubled_cut.2.1 h)

example : HasInteriorPrincipalValue (fun _ => 1) (-2) 0 1 3 := by
  have h := principalValue_of_intervalIntegrable (by norm_num : (-2 : ℝ) < 0) zero_lt_one
    (intervalIntegrable_const (c := (1 : ℝ)))
  norm_num at h
  exact h

example : HasInteriorPrincipalValue id (-1) 0 1 0 :=
  principalValue_of_odd (fun _ _ => rfl) (Eventually.of_forall fun _ =>
    ⟨continuous_id.intervalIntegrable _ _, continuous_id.intervalIntegrable _ _⟩)

-- The numerator need not vanish at the singular point.
example : ∃ L, HasInteriorPrincipalValue (fun x => (1 + x) / x) (-1) 0 1 L := by
  apply exists_principalValue_div_of_differentiableAt (f := fun x => 1 + x) <;> fun_prop
