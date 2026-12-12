/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoiseStabilityChordRigidity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) (hs : 1 < S.card)
    (nonzero : boolFourierCoeff n f S ≠ 0) :
    (1/2 : ℝ)*boolNoiseStab 0 f + (1-1/2)*boolNoiseStab 1 f -
      boolNoiseStab ((1/2)*0+(1-1/2)*1) f ≠ 0 := by
  have h := noise_stability_chord_rigidity f 0 1 (1/2) le_rfl zero_lt_one (by constructor <;> norm_num)
  exact fun eq => nonzero (h.2.2.mp eq S hs)
