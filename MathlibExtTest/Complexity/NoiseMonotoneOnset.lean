/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoiseMonotoneOnset
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (S : Finset (Fin n)) (sz : 2≤S.card) :
    ¬∃ r∈Set.Ioc (0:ℝ) 1,∀ i x,0≤cubeVal (x i)*(boolNoiseOp r (cubeChi n S) x-
      boolNoiseOp r (cubeChi n S) (flipCoord x i)) := by
  intro h; obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<S.card)
  have single := (noise_monotone_onset (cubeChi n S)).1.mp h i ⟨S,hi,by simp⟩
  have ne : S≠{i} := fun e => by rw [e,card_singleton] at sz; omega
  simp [boolFourierCoeff_cubeChi,ne] at single
