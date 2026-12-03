/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.MutantSelectionWindow

/-! Tests for the mutant selection window model, through `selection_ranges` and the lemmas behind
it, on parameter values where the windows can be computed by hand. -/

namespace DomainsTest.Biology.Biophysics.MutantSelectionWindow

open Set Real Domains.Biology.Biophysics.MutantSelectionWindow
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount halfLife)

/-- The wild-type curve agrees with the page's formula: `R₀(2) = 4 / (1 + 2) = 4 / 3` for
`R00 = 4`, `IC50 = 1` and `m = 1`. -/
example : wildTypeR0 4 1 1 2 = 4 / 3 := by
  rw [wildTypeR0_eq one_pos (by norm_num)]
  norm_num

/-- With an unchanged slope (`σ = 0`), `R00 = 4`, `IC50 = 1`, `m = 1`, `s = 1 / 2` and `ρ = 4`:
`R₀ D = 4 / (1 + D)` and `R₀' D = 2 / (1 + D / 4)` cross at `D = 2`, the wild type stops growing
at `Dwt = 3` and the mutant at `Dmut = 4`. The four ranges are `Set.Icc 0 2`, `Set.Ioo 2 3`,
`Set.Ico 3 4` and `Set.Ici 4`, and with half-life `1` (rate `log 2`) after the dose `16` the
concentration is in the mutant selection window for `2 < t < 3`. -/
example :
    mutantSelectionWindow 4 1 1 (1 / 2) 4 0 = Ioo 2 4 ∧
      wildTypeGrowthWindow 4 1 1 = Ico 0 3 ∧
      mutantSelectionWindow 4 1 1 (1 / 2) 4 0 ∩ wildTypeGrowthWindow 4 1 1 = Ioo 2 3 ∧
      mutantSelectionWindow 4 1 1 (1 / 2) 4 0 \ wildTypeGrowthWindow 4 1 1 = Ico 3 4 ∧
      wildTypeGrowthWindow 4 1 1 \ mutantSelectionWindow 4 1 1 (1 / 2) 4 0 = Icc 0 2 ∧
      upperBounds (mutantSelectionWindow 4 1 1 (1 / 2) 4 0) = Ici 4 ∧
      {t | 0 ≤ t ∧ amount (log 2) 0 16 t ∈ mutantSelectionWindow 4 1 1 (1 / 2) 4 0} =
        Ioo 2 3 := by
  have hDwt : (3 : ℝ) = 1 * (4 - 1) ^ (1 / 1 : ℝ) := by norm_num
  have hDmut : (4 : ℝ) = 4 * 1 * (4 * (1 - 1 / 2) - 1) ^ (1 / (1 * (1 + 0)) : ℝ) := by norm_num
  obtain ⟨-, -, -, hW, hne, hub, hranges, -, -⟩ := selection_ranges (by norm_num) one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl hDwt hDmut
  have hne' := hne.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨Dx, -, -, -, hMSW, hS, hdiff, hinter, hdiff', heq, -, htime⟩ := hranges hne'
  have hcross : mutantR0 4 1 1 (1 / 2) 4 0 2 = wildTypeR0 4 1 1 2 := by
    rw [mutantR0_eq_wildTypeR0, wildTypeR0_eq (by norm_num) (by norm_num),
      wildTypeR0_eq one_pos (by norm_num)]
    norm_num
  have hDx : Dx = 2 := ((heq 2 (by norm_num)).mp hcross).symm
  subst hDx
  have hhalf : halfLife (log 2) = 1 := div_self (log_pos one_lt_two).ne'
  have h4 : logb 2 (16 / 4) = 2 := by
    rw [show (16 / 4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, logb_rpow two_pos (by norm_num)]
  have h8 : logb 2 (16 / 2) = 3 := by
    rw [show (16 / 2 : ℝ) = 2 ^ (3 : ℝ) by norm_num, logb_rpow two_pos (by norm_num)]
  refine ⟨hMSW, hW, hinter, hdiff, hdiff', (hub hne').trans hS, ?_⟩
  rw [(htime (log 2) 16 (log_pos one_lt_two) (by norm_num)).1, hhalf, h4, h8, one_mul, one_mul]

/-- With `σ = 0` and `ρ ^ m * (1 - s) = 2 * (1 / 2) = 1`, the mutant is never fitter, so the
mutant selection window is empty; neither strain grows from `Dwt = 3` on. -/
example :
    mutantSelectionWindow 4 1 1 (1 / 2) 2 0 = ∅ ∧
      {D | 0 ≤ D ∧ wildTypeR0 4 1 1 D ≤ 1 ∧ mutantR0 4 1 1 (1 / 2) 2 0 D ≤ 1} = Ici 3 := by
  have hDwt : (3 : ℝ) = 1 * (4 - 1) ^ (1 / 1 : ℝ) := by norm_num
  obtain ⟨-, -, hfit, -, -, -, -, hempty, -⟩ := selection_ranges (Dmut := 2 * 1 *
    (4 * (1 - 1 / 2) - 1) ^ (1 / (1 * (1 + 0)) : ℝ)) (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hDwt rfl
  have hnone : ¬∃ D, 0 ≤ D ∧ wildTypeR0 4 1 1 D < mutantR0 4 1 1 (1 / 2) 2 0 D := by
    rw [hfit]
    norm_num
  have he : mutantSelectionWindow 4 1 1 (1 / 2) 2 0 = ∅ :=
    eq_empty_of_forall_notMem fun D hD => hnone ⟨D, hD.1, hD.2.1⟩
  exact ⟨he, (hempty he).1⟩

/-- A lower slope (`σ = -1 / 2`) makes the mutant fitter at some concentration whatever its cost
and fold change, here `s = 9 / 10` and `ρ = 2`. -/
example : ∃ D, 0 ≤ D ∧ wildTypeR0 4 1 2 D < mutantR0 4 1 2 (9 / 10) 2 (-1 / 2) D :=
  (exists_fitter_iff (by norm_num) one_pos two_pos (by norm_num) (by norm_num) two_pos
    (by norm_num) (by norm_num)).mpr (Or.inl (by norm_num))

/-- The crossing step: where the ratios are equal, the mutant is fitter at every higher
concentration (here `D = 2` and `D = 3` in the first example). -/
example : wildTypeR0 4 1 1 3 < mutantR0 4 1 1 (1 / 2) 4 0 3 := by
  refine wildTypeR0_lt_mutantR0_of_le (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl two_pos (by norm_num) (le_of_eq ?_)
  rw [mutantR0_eq_wildTypeR0, wildTypeR0_eq one_pos (by norm_num),
    wildTypeR0_eq (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Biology.Biophysics.MutantSelectionWindow
