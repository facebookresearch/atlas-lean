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
