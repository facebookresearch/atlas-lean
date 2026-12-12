/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseWindowCovariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (center : (𝔼 x, f x) = 0) :
    let A := (univ : Finset (Finset (Fin n))).erase ∅
    boolNoiseStab 1 f = ∑ S∈A, (boolFourierCoeff n f S)^2 *
      ((1+r^S.card)/(1-r^S.card)-2*r^S.card*(1-r^S.card)/(1-r^S.card)^2) := by
  intro A
  simpa [A] using (cube_noise_window_covariance f r hr center).1 1
