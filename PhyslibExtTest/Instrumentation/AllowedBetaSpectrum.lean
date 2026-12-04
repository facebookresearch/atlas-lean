/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Instrumentation.AllowedBetaSpectrum
import Mathlib.Tactic.NormNum

open Real Set
open WantedExt.Physics

namespace PhyslibExtTest.Instrumentation.AllowedBetaSpectrum

private noncomputable def density (W : ℝ) : ℝ :=
  if 1 ≤ W ∧ W ≤ 2 then √(W ^ 2 - 1) * W * (2 - W) ^ 2 else 0

private lemma one_lt_two : (1 : ℝ) < 2 := by norm_num

private lemma density_zero_of_not_mem (W : ℝ) (hW : W ∉ Ioo (1 : ℝ) 2) : density W = 0 := by
  obtain ⟨_, hn, hp, _⟩ := (allowedBetaSpectrum_shape one_lt_two).1
  exact le_antisymm (le_of_not_gt fun h ↦ hW ((hp W).1 h)) (hn W)

example : 0 < density (3 / 2) :=
  ((allowedBetaSpectrum_shape one_lt_two).1.2.2.1 _).2 (by norm_num [mem_Ioo])

example : density 1 = 0 ∧ density 2 = 0 ∧ density (-2) = 0 ∧ density 3 = 0 :=
  ⟨density_zero_of_not_mem _ (by norm_num [mem_Ioo]),
    density_zero_of_not_mem _ (by norm_num [mem_Ioo]),
    density_zero_of_not_mem _ (by norm_num [mem_Ioo]),
    density_zero_of_not_mem _ (by norm_num [mem_Ioo])⟩

example : √(density (3 / 2) / (√((3 / 2 : ℝ) ^ 2 - 1) * (3 / 2))) = 1 / 2 := by
  have h := (allowedBetaSpectrum_shape one_lt_two).2.2.2 (3 / 2) (by norm_num [mem_Ioo])
  change √(density (3 / 2) / (√((3 / 2 : ℝ) ^ 2 - 1) * (3 / 2))) = 2 - 3 / 2 at h
  rw [h]
  norm_num

end PhyslibExtTest.Instrumentation.AllowedBetaSpectrum
