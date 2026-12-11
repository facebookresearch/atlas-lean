/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubePosteriorPriorIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (r : ℝ) (hr : r∈Set.Ioo (0:ℝ) 1) (p q : BoolCube n → ℝ)
    (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x) (mp : (𝔼 x,p x)=1) (mq : (𝔼 x,q x)=1) (ne : p≠q) :
    ∃ i y,boolNoiseOp r (fun x => cubeVal (x i)*p x) y/boolNoiseOp r p y ≠
      boolNoiseOp r (fun x => cubeVal (x i)*q x) y/boolNoiseOp r q y := by
  by_contra! matchAt
  exact ne ((cube_posterior_prior_identification r hr).2 p q ⟨hp,mp⟩ ⟨hq,mq⟩ |>.mp matchAt)
