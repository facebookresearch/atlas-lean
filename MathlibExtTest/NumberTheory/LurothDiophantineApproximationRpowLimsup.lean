/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.LurothDiophantineApproximationRpowLimsup

open MetaMathlibExt

private noncomputable def firstTriple (x : ℝ) : ℚ × ℕ × ℕ :=
  (lurothConvergent (lurothDigitSeq x) 0, lurothDenominator (lurothDigitSeq x) 0,
    lurothDigitSeq x 0)

private theorem firstTriple_half : firstTriple (1 / 2) = (1 / 3, 3, 3) := by
  have hd : lurothDigitSeq (1 / 2 : ℝ) 0 = 3 := by
    norm_num [lurothDigitSeq, lurothDigit, Nat.floor_eq_iff]
  norm_num [firstTriple, lurothConvergent, lurothDenominator, hd]

-- Independently compute the first triple at an interior point of the same cylinder.
example : firstTriple (2 / 5) = (1 / 3, 3, 3) := by
  have hd : lurothDigitSeq (2 / 5 : ℝ) 0 = 3 := by
    norm_num [lurothDigitSeq, lurothDigit, Nat.floor_eq_iff]
  norm_num [firstTriple, lurothConvergent, lurothDenominator, hd]

private theorem thirdTriple_mem : ((1 / 3 : ℚ), 3, 3) ∈ lurothTripleSet :=
  mem_lurothTripleSet_iff.mpr ⟨1 / 2, by norm_num [Set.mem_Ioc], 0, firstTriple_half.symm⟩

-- At τ = 0 the half-open cylinder cuts off the larger approximation window at 1/2.
example : ((1 / 3 : ℚ), 3, 3) ∈ {t ∈ lurothTripleSet |
    (1 / 2 : ℝ) ∈ Set.Ioo (t.1 : ℝ) (t.1 + ((t.2.1 : ℝ) ^ (1 + (0 : ℝ)))⁻¹) ∩
      Set.Ioc (t.1 : ℝ) (t.1 + (((t.2.2 : ℝ) - 1) * t.2.1)⁻¹)} := by
  refine ⟨thirdTriple_mem, ?_⟩
  norm_num [Set.mem_Ioo, Set.mem_Ioc]

-- At τ = 0 the window alone would admit 3/5, but the cylinder excludes it.
example : ((1 / 3 : ℚ), 3, 3) ∉ {t ∈ lurothTripleSet |
    (3 / 5 : ℝ) ∈ Set.Ioo (t.1 : ℝ) (t.1 + ((t.2.1 : ℝ) ^ (1 + (0 : ℝ)))⁻¹) ∩
      Set.Ioc (t.1 : ℝ) (t.1 + (((t.2.2 : ℝ) - 1) * t.2.1)⁻¹)} := by
  intro h
  have hc := h.2.2.2
  norm_num at hc

-- At τ = 1 the approximation window is shorter and excludes its right endpoint, 4/9.
example : ((1 / 3 : ℚ), 3, 3) ∉ {t ∈ lurothTripleSet |
    (4 / 9 : ℝ) ∈ Set.Ioo (t.1 : ℝ) (t.1 + ((t.2.1 : ℝ) ^ (1 + (1 : ℝ)))⁻¹) ∩
      Set.Ioc (t.1 : ℝ) (t.1 + (((t.2.2 : ℝ) - 1) * t.2.1)⁻¹)} := by
  intro h
  have hr := h.2.1.2
  norm_num [Real.rpow_natCast] at hr

-- Check both sides at zero without transferring membership across the new equality.
example : (0 : ℝ) ∈ lurothWellApproximableSet (fun q => ((q : ℝ) ^ (0 : ℝ))⁻¹) ↔
    {t ∈ lurothTripleSet |
      (0 : ℝ) ∈ Set.Ioo (t.1 : ℝ) (t.1 + ((t.2.1 : ℝ) ^ (1 + (0 : ℝ)))⁻¹) ∩
        Set.Ioc (t.1 : ℝ) (t.1 + (((t.2.2 : ℝ) - 1) * t.2.1)⁻¹)}.Infinite := by
  apply iff_of_false
  · intro h
    exact lt_irrefl _ (mem_lurothWellApproximableSet_iff.mp h).1.1
  · intro h
    obtain ⟨t, ht, hz⟩ := h.nonempty
    exact lt_irrefl _ (Ioo_subset_Ioo_of_mem_lurothTripleSet ht
      (by simpa only [add_zero, Real.rpow_one, one_div] using hz.1)).1

-- A client excludes 1, which is in the unit interval but not in any open window at τ = 0.
example : (1 : ℝ) ∉ lurothWellApproximableSet (fun q => ((q : ℝ) ^ (0 : ℝ))⁻¹) := by
  rw [lurothWellApproximableSet_rpow_eq_limsup 0 le_rfl]
  intro h
  obtain ⟨t, ht, hx⟩ := h.nonempty
  exact lt_irrefl _ (Ioo_subset_Ioo_of_mem_lurothTripleSet ht
    (by simpa only [add_zero, Real.rpow_one, one_div] using hx.1)).2
