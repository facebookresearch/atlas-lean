/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeConvolutionPowerLimits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Filter
open scoped Topology

example {n : ℕ} (p : BoolCube n → ℝ) (nn : ∀ x,0≤p x) (unit : (𝔼 x,p x)=1)
    (S : Finset (Fin n)) (neg : boolFourierCoeff n p S= -1) :
    ¬ ∃ g : BoolCube n → ℝ,∀ x,Tendsto
      (fun j : ℕ => Nat.rec (motive := fun _ => BoolCube n → ℝ) p (fun _ f => boolConv f p) j x)
      atTop (𝓝 (g x)) := by
  intro h; exact ((cube_convolution_power_limits p nn unit).2.2.mp h S) neg
