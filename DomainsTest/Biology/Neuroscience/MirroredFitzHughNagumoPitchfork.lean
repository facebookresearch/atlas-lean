/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.MirroredFitzHughNagumoPitchfork

/-! # Frozen recovery and the signs of the organizing derivatives -/

@[expose] public section

open MirroredFitzHughNagumo

-- At zero rate the slow equation vanishes independently of recovery. At this state the
-- fast equation vanishes too, but solving the slow nullcline would require `n = 1`.
example : field 0 0 0 0 0 0 = 0 ∧ activation 0 ≠ 0 := by
  norm_num [field, activation, Prod.ext_iff]

example : iteratedDeriv 3 (reduced criticalVoltage 0 0) 0 < 0 ∧
    deriv (fun x => deriv (fun d => reduced criticalVoltage d 0 x) 0) 0 < 0 := by
  obtain ⟨_, _, _, _, h₃, _, hm⟩ := pitchfork_derivatives
  rw [h₃, hm]
  constructor <;> linarith [Real.sqrt_nonneg 15]

-- An offset perturbation already contributes a constant to the transformed slow component.
example (b ε : ℝ) :
    let k := deriv activation (-1 - b)
    let W := field b (1 - activation (-1 - b)) (2 / 3) ε (-1) 1
    W.1 - W.2 / k = -1 := by
  dsimp only [field]
  ring

-- On the tangent line the critical polynomial has a mixed term, even at critical slope.
example (z l : ℝ) : z ^ 2 - z ^ 3 / 3 - (z + l) ^ 2 = -(z ^ 3) / 3 - l ^ 2 - 2 * z * l := by
  simpa using tangent_polynomial_translation 1 0 z l
