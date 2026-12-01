/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.BarnyardMultiplet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal unitInterval
open Domains.Biology.Omics.BarnyardMultiplet

/-! ### The estimator -/

-- An equal mixture with 0.8% mixed barcodes estimates a multiplet rate of 1.6%.
example : barnyardEstimator (1 / 2) (8 / 1000) = 16 / 1000 := by
  rw [barnyardEstimator_one_half]
  norm_num

-- For `p = 1 / 4`, a doublet is mixed with probability `2 · (1 / 4) · (3 / 4) = 3 / 8`.
example : barnyardEstimator (1 / 4) (3 / 80) = 1 / 10 := by
  norm_num [barnyardEstimator]

-- With one species only, `2p(1 - p) = 0`, and the estimate is `0` by `x / 0 = 0`.
example (x : ℝ) : barnyardEstimator 0 x = 0 := by
  simp [barnyardEstimator]

example (x : ℝ) : barnyardEstimator 1 x = 0 := by
  simp [barnyardEstimator]

/-! ### Poisson loading -/

-- At a mean of one cell per partition, `m(1) = 1 - 1 / (e - 1) ≈ 0.418`.
example : 0.418 < Po(1)[|Ici 1].real (Ici 2) ∧ Po(1)[|Ici 1].real (Ici 2) < 0.419 := by
  rw [multiplet_fraction_poisson one_pos, NNReal.coe_one]
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have h3 : (0 : ℝ) < exp 1 - 1 := by linarith
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ h3]
    nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ h3]
    nlinarith

-- A loading of one cell per partition gives more multiplets than half a cell per partition.
example : Po(1 / 2)[|Ici 1].real (Ici 2) < Po(1)[|Ici 1].real (Ici 2) :=
  strictMonoOn_multiplet_fraction_poisson (show (0 : ℝ≥0) < 1 / 2 by norm_num)
    (show (0 : ℝ≥0) < 1 by norm_num) (by norm_num)

/-! ### Mixed partitions -/

-- A single cell is never mixed.
example (p : I) :
    setBer(Iio 1, p).real {S | (∃ i < 1, i ∈ S) ∧ ∃ i < 1, i ∉ S} = 0 := by
  rw [setBernoulli_real_mixed p one_ne_zero]
  ring

-- A doublet is mixed with probability `2p(1 - p)`.
example (p : I) :
    setBer(Iio 2, p).real {S | (∃ i < 2, i ∈ S) ∧ ∃ i < 2, i ∉ S} = 2 * p * (1 - p) := by
  rw [setBernoulli_real_mixed p two_ne_zero]
  ring

-- In an equal mixture, a triplet is mixed with probability `1 - 1 / 8 - 1 / 8 = 3 / 4`, more
-- than the `1 / 2` of a doublet.
example : (1 : ℝ) - (1 / 2) ^ 3 - (1 - 1 / 2) ^ 3 = 3 / 4 := by norm_num

example : 2 * (1 / 2 : ℝ) * (1 - 1 / 2) < 1 - (1 / 2) ^ 3 - (1 - 1 / 2) ^ 3 :=
  two_mul_mul_one_sub_lt (by norm_num) (by norm_num) le_rfl

-- The bound `2p(1 - p) ≤ h_j(p)` holds at the ends `p = 0` and `p = 1`, where both sides vanish
-- for `j ≥ 1`.
example (j : ℕ) (hj : 2 ≤ j) : 2 * (0 : ℝ) * (1 - 0) ≤ 1 - 0 ^ j - (1 - 0) ^ j :=
  (doublet_mixing_le le_rfl zero_le_one hj).2

/-! ### Sums over the loading law -/

-- When every partition holds two cells, the mixed fraction attains the doublet bound.
example (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' j, (Measure.dirac 2 : Measure ℕ).real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) =
      2 * p * (1 - p) * (Measure.dirac 2 : Measure ℕ).real (Ici 2) := by
  rw [tsum_mixing_eq_iff _ hp0 hp1]
  simp

-- When every partition holds three cells, the bound is strict.
example (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' j, (Measure.dirac 3 : Measure ℕ).real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) ≠
      2 * p * (1 - p) * (Measure.dirac 3 : Measure ℕ).real (Ici 2) := by
  rw [Ne, tsum_mixing_eq_iff _ hp0 hp1]
  simp
