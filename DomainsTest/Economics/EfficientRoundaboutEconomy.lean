/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.EfficientRoundaboutEconomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for TFP of the efficient roundabout economy

At `a = 2`, `α = 1 / 2` and `L = 1`, the unique efficient intermediate input is
`X = 1`, with output `Y = 2`, consumption `C = 1` and TFP `A = C / L = 1`: the
intermediate share is `X = (1 - α) * Y`, the consumption share is `C = α * Y`,
and the log-log derivative of TFP in `a` is `1 / α = 2`.

At `a = 2`, `α = 1 / 2` and `L = 4`, the unique efficient intermediate input is
`X = 4`, with output `Y = 8`, consumption `C = 4` and TFP `A = C / L = 1`: the
same TFP as at `L = 1`, showing TFP does not depend on labor. At `a = 3`,
`α = 1 / 3` and `L = 8`, the unique efficient intermediate input is `X = 64`,
with output `Y = 96`, consumption `C = 32` and TFP `A = C / L = 4`.

Source: S. Bigio and J. La'O, "Distortions in production networks",
The Quarterly Journal of Economics 135(4):2187–2253, 2020,
https://doi.org/10.1093/qje/qjaa018: Section 6.4, the efficient roundabout economy,
equations (30)–(31), after Basu (1995) and Jones (2011, 2013). Locators are to the
working paper of April 22, 2020, with page numbers as printed. Page 34.
-/

namespace DomainsTest.Economics.EfficientRoundaboutEconomy

open WantedExt.Economics.EfficientRoundaboutEconomyWanted

/-- TFP at the test parameters: `efficientTFP 2 (1 / 2) = 1`. -/
private theorem tfp_test_value : efficientTFP 2 (1 / 2) = 1 := by
  unfold efficientTFP
  have h1 : ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 := by norm_num
  have h2 : (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h1, h2, Real.rpow_one, Real.rpow_natCast]
  norm_num

/-- Output at the test parameters and efficient input: `output 2 (1 / 2) 1 1 = 2`. -/
private theorem output_test_value : output 2 (1 / 2) 1 1 = 2 := by
  unfold output
  rw [Real.one_rpow, Real.one_rpow]
  norm_num

/-- At the test parameters, the only efficient input is `X = 1`. -/
private theorem efficient_test_unique (X : ℝ)
    (hX : IsEfficient 2 (1 / 2) 1 X) : X = 1 := by
  have hmain := efficientRoundaboutEconomy_tfp 2 (1 / 2) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hXshare, hCshare, hTFP⟩ :=
    hmain.2.1 X (output 2 (1 / 2) 1 X) (output 2 (1 / 2) 1 X - X) rfl (by ring)
      hX
  rw [tfp_test_value, div_one] at hTFP
  have hY : output 2 (1 / 2) 1 X = 2 := by linarith
  rw [hY] at hXshare
  norm_num at hXshare
  exact hXshare

/-- At the test parameters, `X = 1` is efficient. -/
private theorem efficient_test_one : IsEfficient 2 (1 / 2) 1 1 := by
  have hmain := efficientRoundaboutEconomy_tfp 2 (1 / 2) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨W, hW, -⟩ := hmain.1
  have hW1 : W = 1 := efficient_test_unique W hW
  rw [hW1] at hW
  exact hW

/-- Efficiency holds at `X = 1` for the test parameters. -/
example : IsEfficient 2 (1 / 2) 1 1 := efficient_test_one

/-- At the test parameters, `X = 0` is not efficient. -/
example : ¬ IsEfficient 2 (1 / 2) 1 0 := by
  intro h0
  have h01 : (0 : ℝ) = 1 := efficient_test_unique 0 h0
  norm_num at h01

/-- At the test parameters, the efficient point has intermediate share
`X = (1 - α) * Y`, consumption share `C = α * Y` and `C / L = efficientTFP a α`. -/
example : (1 : ℝ) = (1 - 1 / 2) * 2 ∧ (1 : ℝ) = (1 / 2) * 2 ∧
    (1 : ℝ) / 1 = efficientTFP 2 (1 / 2) := by
  exact (efficientRoundaboutEconomy_tfp 2 (1 / 2) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 1 2 1 output_test_value.symm (by norm_num)
    efficient_test_one

/-- At the test parameters, the log-log derivative of TFP in `a` is `2`. -/
example : deriv (fun u => Real.log (efficientTFP (Real.exp u) (1 / 2))) 0 = 2 := by
  have hmain := efficientRoundaboutEconomy_tfp 2 (1 / 2) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h := hmain.2.2 0
  rw [h]
  norm_num

/-- Square root of `4` as a real power: `(4 : ℝ) ^ ((1 / 2) : ℝ) = 2`. -/
private theorem rpow_half_four : ((4 : ℝ)) ^ ((1 / 2) : ℝ) = 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-- Output at `a = 2`, `α = 1 / 2`, `L = 4` and the efficient input:
`output 2 (1 / 2) 4 4 = 8`. -/
private theorem output_test_value_L4 : output 2 (1 / 2) 4 4 = 8 := by
  unfold output
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, rpow_half_four]
  norm_num

/-- At `a = 2`, `α = 1 / 2`, `L = 4`, the only efficient input is `X = 4`. -/
private theorem efficient_test_unique_L4 (X : ℝ)
    (hX : IsEfficient 2 (1 / 2) 4 X) : X = 4 := by
  have hmain := efficientRoundaboutEconomy_tfp 2 (1 / 2) 4 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hXshare, hCshare, hTFP⟩ :=
    hmain.2.1 X (output 2 (1 / 2) 4 X) (output 2 (1 / 2) 4 X - X) rfl (by ring)
      hX
  rw [tfp_test_value] at hTFP
  have hY : output 2 (1 / 2) 4 X = 8 := by linarith
  rw [hY] at hXshare
  norm_num at hXshare
  exact hXshare

/-- At `a = 2`, `α = 1 / 2`, `L = 4`, `X = 4` is efficient. -/
private theorem efficient_test_four : IsEfficient 2 (1 / 2) 4 4 := by
  have hmain := efficientRoundaboutEconomy_tfp 2 (1 / 2) 4 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨W, hW, -⟩ := hmain.1
  have hW4 : W = 4 := efficient_test_unique_L4 W hW
  rw [hW4] at hW
  exact hW

/-- Efficiency holds at `X = 4` for `a = 2`, `α = 1 / 2`, `L = 4`. -/
example : IsEfficient 2 (1 / 2) 4 4 := efficient_test_four

/-- At `a = 2`, `α = 1 / 2`, `L = 4`, `X = 0` is not efficient. -/
example : ¬ IsEfficient 2 (1 / 2) 4 0 := by
  intro h0
  have h04 : (0 : ℝ) = 4 := efficient_test_unique_L4 0 h0
  norm_num at h04

/-- At `a = 2`, `α = 1 / 2`, `L = 4`, the efficient point has intermediate share
`X = (1 - α) * Y`, consumption share `C = α * Y` and `C / L = efficientTFP a α`. -/
example : (4 : ℝ) = (1 - 1 / 2) * 8 ∧ (4 : ℝ) = (1 / 2) * 8 ∧
    (4 : ℝ) / 4 = efficientTFP 2 (1 / 2) := by
  exact (efficientRoundaboutEconomy_tfp 2 (1 / 2) 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 4 8 4 output_test_value_L4.symm (by norm_num)
    efficient_test_four

/-- TFP at `a = 3`, `α = 1 / 3`: `efficientTFP 3 (1 / 3) = 4`. -/
private theorem tfp_test_value_third : efficientTFP 3 (1 / 3) = 4 := by
  unfold efficientTFP
  have h1 : ((1 : ℝ) - 1 / 3) / (1 / 3) = ((2 : ℕ) : ℝ) := by norm_num
  have h2 : (1 : ℝ) / (1 / 3) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

/-- Cube root of `8` as a real power: `(8 : ℝ) ^ ((1 / 3) : ℝ) = 2`. -/
private theorem rpow_third_eight : ((8 : ℝ)) ^ ((1 / 3) : ℝ) = 2 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-- `(64 : ℝ) ^ ((2 / 3) : ℝ) = 16`. -/
private theorem rpow_two_third_sixtyfour : ((64 : ℝ)) ^ ((2 / 3) : ℝ) = 16 := by
  have h64 : (64 : ℝ) = (2 : ℝ) ^ ((6 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  rw [h64, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ((6 : ℕ) : ℝ) * (2 / 3) = ((4 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  norm_num

/-- Output at `a = 3`, `α = 1 / 3`, `L = 8` and the efficient input:
`output 3 (1 / 3) 8 64 = 96`. -/
private theorem output_test_value_third : output 3 (1 / 3) 8 64 = 96 := by
  unfold output
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, rpow_two_third_sixtyfour,
    rpow_third_eight]
  norm_num

/-- At `a = 3`, `α = 1 / 3`, `L = 8`, the only efficient input is `X = 64`. -/
private theorem efficient_test_unique_third (X : ℝ)
    (hX : IsEfficient 3 (1 / 3) 8 X) : X = 64 := by
  have hmain := efficientRoundaboutEconomy_tfp 3 (1 / 3) 8 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hXshare, hCshare, hTFP⟩ :=
    hmain.2.1 X (output 3 (1 / 3) 8 X) (output 3 (1 / 3) 8 X - X) rfl (by ring)
      hX
  rw [tfp_test_value_third] at hTFP
  have hY : output 3 (1 / 3) 8 X = 96 := by linarith
  rw [hY] at hXshare
  norm_num at hXshare
  exact hXshare

/-- At `a = 3`, `α = 1 / 3`, `L = 8`, `X = 64` is efficient. -/
private theorem efficient_test_sixtyfour : IsEfficient 3 (1 / 3) 8 64 := by
  have hmain := efficientRoundaboutEconomy_tfp 3 (1 / 3) 8 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨W, hW, -⟩ := hmain.1
  have hW64 : W = 64 := efficient_test_unique_third W hW
  rw [hW64] at hW
  exact hW

/-- Efficiency holds at `X = 64` for `a = 3`, `α = 1 / 3`, `L = 8`. -/
example : IsEfficient 3 (1 / 3) 8 64 := efficient_test_sixtyfour

/-- At `a = 3`, `α = 1 / 3`, `L = 8`, `X = 0` is not efficient. -/
example : ¬ IsEfficient 3 (1 / 3) 8 0 := by
  intro h0
  have h064 : (0 : ℝ) = 64 := efficient_test_unique_third 0 h0
  norm_num at h064

/-- At `a = 3`, `α = 1 / 3`, `L = 8`, the efficient point has intermediate share
`X = (1 - α) * Y`, consumption share `C = α * Y` and `C / L = efficientTFP a α`. -/
example : (64 : ℝ) = (1 - 1 / 3) * 96 ∧ (32 : ℝ) = (1 / 3) * 96 ∧
    (32 : ℝ) / 8 = efficientTFP 3 (1 / 3) := by
  exact (efficientRoundaboutEconomy_tfp 3 (1 / 3) 8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 64 96 32 output_test_value_third.symm
    (by norm_num) efficient_test_sixtyfour

end DomainsTest.Economics.EfficientRoundaboutEconomy
