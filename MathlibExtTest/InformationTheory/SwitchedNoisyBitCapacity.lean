/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SwitchedNoisyBitCapacity

open InformationTheory Real

-- A noiseless active channel and a half-time budget give a strict advantage over hidden gating.
example : log 2 - binEntropy (1/4) < (1/2)*log 2 := by
  have h := (switched_noisy_bit_capacity (1/2) 0 (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2.2
  have neq := h.2.not.mpr (by norm_num)
  have strict := lt_of_le_of_ne h.1 neq
  norm_num at strict
  exact strict

-- Both maxima are attained, here with a noiseless active channel and a half-time budget.
example : ∃ w ∈ Set.Icc (0:ℝ) (1/2), ∃ r ∈ Set.Icc (0:ℝ) 1,
    binEntropy ((1-w)/2+w*((1-r)*0+r*(1-0))) - ((1-w)*log 2+w*binEntropy 0) =
      (1/2)*(log 2 - binEntropy 0) :=
  ⟨1/2, by constructor <;> norm_num, 1/2, by constructor <;> norm_num, by
    norm_num [binEntropy_zero]; rw [show binEntropy (1/2) = log 2 by simp [one_div]]; ring⟩

example : ∃ r ∈ Set.Icc (0:ℝ) 1,
    binEntropy ((1-r)*((1-1/2)/2+1/2*0)+r*(1-((1-1/2)/2+1/2*0))) -
      binEntropy ((1-1/2)/2+1/2*0) = log 2 - binEntropy ((1-1/2)/2+1/2*0) :=
  ⟨1/2, by constructor <;> norm_num, by norm_num; simp [one_div]⟩

-- A fair active channel makes the two maxima equal even for `0 < s < 1`.
example : log 2 - binEntropy ((1-1/3)/2+1/3*(1/2)) = (1/3)*(log 2 - binEntropy (1/2)) :=
  (switched_noisy_bit_capacity (1/3) (1/2) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2.2.2.mpr (Or.inr (Or.inr rfl))
