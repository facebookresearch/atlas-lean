/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Adsorption.AdsorptionSelectivity
import Mathlib.Tactic.NormNum.Ineq

/-!
# Checks for adsorption selectivity

Exact binary and ternary examples test the two bulk conventions on positive mixture data.
The final check separates a zero-input value of the total quotient from physical selectivity.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.AdsorptionSelectivity

-- Loadings 3:2 against a 1:2 bulk ratio give selectivity 3, not 3/2.
private theorem binary_value : adsorptionSelectivity 3 2 (1 / 3) (2 / 3) = 3 := by
  norm_num [adsorptionSelectivity]

private theorem binary_reverse : adsorptionSelectivity 2 3 (2 / 3) (1 / 3) = 1 / 3 := by
  rw [adsorptionSelectivity_reciprocal, binary_value, one_div]

-- Both adjacent pairs have selectivity 3; the first over the third has selectivity 9.
private theorem three_component_chain :
    adsorptionSelectivity 3 2 (1 / 6) (1 / 3) * adsorptionSelectivity 2 1 (1 / 3) (1 / 2) = 9 := by
  rw [adsorptionSelectivity_chain _ _ _ _ _ _ (by norm_num) (by norm_num)]
  norm_num [adsorptionSelectivity]

-- At pressure 6, unit coefficients give fugacities (2,4); (2,3) gives (4,12).
private theorem binary_ideal : adsorptionSelectivity 3 2 2 4 = 3 := by
  calc
    _ = adsorptionSelectivity 3 2 (1 / 3) (2 / 3) :=
      adsorptionSelectivity_equal_coefficients (φ := 1) (P := 6) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    _ = 3 := binary_value

private theorem binary_nonideal : adsorptionSelectivity 3 2 4 12 = 9 / 2 := by
  calc
    _ = adsorptionSelectivity 3 2 (1 / 3) (2 / 3) * (3 / 2) :=
      adsorptionSelectivity_fugacity_correction (P := 6) (by norm_num) (by norm_num) (by norm_num)
    _ = 9 / 2 := by rw [binary_value]; norm_num

private theorem binary_adsorbed_fractions :
    adsorptionSelectivity (3 / 5) (2 / 5) (1 / 3) (2 / 3) = 3 :=
  (adsorptionSelectivity_of_adsorbed_fractions 3 2 _ _ (by norm_num : (5 : ℝ) ≠ 0)).trans
    binary_value

private theorem binary_enrichment : (1 / 3 : ℝ) < 3 / (3 + 2) := by
  apply (one_lt_adsorptionSelectivity_binary_iff (yⱼ := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mp
  rw [binary_value]
  norm_num

-- The two distinctions in the definition matter even with strictly positive mixture data.
private theorem nonideal_opposite_sides :
    1 < adsorptionSelectivity 2 3 1 2 ∧ adsorptionSelectivity 2 3 (1 / 2) (1 / 2) < 1 := by
  obtain ⟨hf, hy⟩ := fugacity_selectivity_without_composition_enrichment
  rw [hf, hy]
  norm_num

private theorem ternary_adsorbed_fraction :
    adsorptionSelectivity (1 / 5) (1 / 10) (1 / 10) (1 / 10) = 2 ∧
      (1 / 5 : ℝ) / (1 / 5 + 1 / 10 + 10) = 2 / 103 ∧ (2 / 103 : ℝ) < 1 / 10 := by
  rw [ternary_relative_enrichment_without_absolute_enrichment.2.1]
  norm_num

-- The same affinities (3,2) yield the same fugacity selectivity in two different loading laws.
private theorem linear_and_saturating :
    adsorptionSelectivity 6 2 2 1 = 3 / 2 ∧ adsorptionSelectivity 12 4 2 1 = 3 / 2 := by
  constructor
  · exact adsorptionSelectivity_henry (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact adsorptionSelectivity_competitive_langmuir (M := 18) (D := 1 + 3 * 2 + 2 * 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Two independent saturating uptake laws need not have constant selectivity. Change pressure
-- at fixed composition, then composition at fixed pressure (the bulk gas is ideal).
private theorem pressure_and_composition_dependence :
    let s (y P : ℝ) :=
      let f := y * P
      let g := (1 - y) * P
      adsorptionSelectivity (f / (1 + f)) (g / (1 + g)) f g
    s (1 / 3) 3 = 3 / 2 ∧ s (1 / 3) 6 = 5 / 3 ∧ s (1 / 2) 3 = 1 := by
  norm_num [adsorptionSelectivity]

-- A matching positive ratio gives exactly one; an absent bulk component is outside the model.
private theorem equality_and_zero_boundary :
    adsorptionSelectivity 1 2 (1 / 3) (2 / 3) = 1 ∧ adsorptionSelectivity 1 2 0 1 = 0 := by
  norm_num [adsorptionSelectivity]

end Domains.Chemistry.Adsorption.AdsorptionSelectivity
