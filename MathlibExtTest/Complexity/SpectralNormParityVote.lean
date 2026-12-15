/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SpectralNormParityVote
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) (h : (1:ℝ) = ∑ S, |boolFourierCoeff 3 f S|) :
    ∃ (S : Fin 12 → Finset (Fin 3)) (v : Fin 12 → Bool), ∀ x,
      |1 * (𝔼 j, cubeVal (v j) * cubeChi 3 (S j) x) - f x| < 1 := by
  apply sparse_parity_approximation (by decide) (by decide) f h (by norm_num) (by norm_num)
  norm_num
