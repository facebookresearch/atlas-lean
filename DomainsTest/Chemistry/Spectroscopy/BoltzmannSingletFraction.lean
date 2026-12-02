/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Spectroscopy.BoltzmannSingletFraction

/-!
# Checks of the singlet population and gap inversion

Zero gap gives one singlet out of four equally weighted sublevels. At positive Boltzmann
constant and temperature, gaps of `k_B T log 2` and `−k_B T log 3` give fractions `1 / 7` and
`1 / 2` respectively. The final checks recover an arbitrary gap and an arbitrary fraction in
`(0, 1)` by going around the inverse in each direction.
-/

@[expose] public section

namespace Domains.Chemistry.Spectroscopy.BoltzmannSingletFraction

private theorem zero_gap_check (k_B T : ℝ) : singletFraction 0 k_B T = 1 / 4 := by
  norm_num [singletFraction]

private theorem positive_gap_check {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    singletFraction (k_B * T * Real.log 2) k_B T = 1 / 7 := by
  rw [singletFraction, mul_div_cancel_left₀ _ (mul_pos hk hT).ne', Real.exp_log (by norm_num)]
  norm_num

private theorem inverted_gap_check {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    singletFraction (-(k_B * T * Real.log 3)) k_B T = 1 / 2 := by
  rw [singletFraction, neg_div, mul_div_cancel_left₀ _ (mul_pos hk hT).ne', Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

private theorem recover_gap_check (ΔE : ℝ) {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    let f := singletFraction ΔE k_B T
    k_B * T * Real.log ((1 - f) / (3 * f)) = ΔE :=
  ((singletFraction_eq_iff_gap_eq hk hT (singletFraction_mem_Ioo ΔE k_B T)).mp rfl).symm

private theorem recover_fraction_check {f k_B T : ℝ} (hf : f ∈ Set.Ioo 0 1)
    (hk : 0 < k_B) (hT : 0 < T) :
    singletFraction (k_B * T * Real.log ((1 - f) / (3 * f))) k_B T = f :=
  (singletFraction_eq_iff_gap_eq hk hT hf).mpr rfl

end Domains.Chemistry.Spectroscopy.BoltzmannSingletFraction
