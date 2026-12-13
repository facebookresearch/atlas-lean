/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.Lebesgue.CantorTubeVolume
import MathlibExt.MeasureTheory.Measure.Lebesgue.CantorFunction
import Mathlib.Analysis.Real.Cardinality

open Set Metric MeasureTheory Cardinal CantorTubeVolume

-- Exercise 10.3.10(a,b): the finite interval representation and the actual measure,
-- without silently converting a possibly infinite measure to a real number.
example (n : ℕ) : (∃ A : Finset ℝ, A.card = 2 ^ n ∧
    preCantorSet n = ⋃ a ∈ A, Icc a (a + (1 / 3 : ℝ) ^ n)) ∧
    IsClosed (preCantorSet n) ∧ volume (preCantorSet n) = ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
  have hc := isCompact_Icc.of_isClosed_subset (isClosed_preCantorSet n)
    preCantorSet_subset_unitInterval
  refine ⟨(stage_profile n).1, isClosed_preCantorSet n, ?_⟩
  rw [← (stage_profile n).2, measureReal_def, ENNReal.ofReal_toReal hc.measure_ne_top]

-- The remaining claims in (a,c,d) follow from existing results about this same Cantor set.
example : IsClosed cantorSet ∧ volume cantorSet = 0 ∧
    Nonempty (cantorSet ≃ Icc (0 : ℝ) 1) := by
  refine ⟨isClosed_cantorSet, volume_cantorSet, Cardinal.eq.mp ?_⟩
  rw [Cardinal.mk_congr cantorSetEquivNatToBool, ← Cardinal.power_def, Cardinal.mk_bool,
    Cardinal.mk_nat, Cardinal.two_power_aleph0, Cardinal.mk_Icc_real zero_lt_one]

-- Filling is inclusive at the threshold and fails even for a positive smaller radius.
example : cthickening (1 / 6 : ℝ) cantorSet = Icc (-(1 / 6)) (1 + 1 / 6) ∧
    cthickening (1 / 7 : ℝ) cantorSet ≠ Icc (-(1 / 7)) (1 + 1 / 7) := by
  refine ⟨(fill_iff (by norm_num)).mpr le_rfl, fun he => ?_⟩
  have h := (fill_iff (by norm_num)).mp he
  norm_num at h

-- Strictly inside one scale band the closed tube has length exactly one.
example : volume.real (cthickening (1 / 12 : ℝ) cantorSet) = 1 := by
  rw [tube_length 1 (by norm_num) (by norm_num)]; norm_num

-- At a shared band endpoint both indexed formulas give the same length.
example : let r : ℝ := 1 / 18
    volume.real (cthickening r cantorSet) = 8 / 9 ∧
      (2 / 3 : ℝ) + 4 * r = volume.real (cthickening r cantorSet) ∧
      (2 / 3 : ℝ) ^ 2 + 8 * r = volume.real (cthickening r cantorSet) := by
  intro r
  have h1 := tube_length 1 (r := r) (by norm_num [r]) (by norm_num [r])
  have h2 := tube_length 2 (r := r) (by norm_num [r]) (by norm_num [r])
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; norm_num [r]
  · rw [h1]; norm_num
  · rw [h2]; norm_num
