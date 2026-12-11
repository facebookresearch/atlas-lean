/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.TwoOscillatorKuramotoPhaseDiff

/-! Tests for the two-oscillator Kuramoto phase-difference reduction: on distinct natural
frequencies with nonzero coupling, the phase difference moves at `Δω - K sin φ` and the
mean phase at the constant velocity `(ω 0 + ω 1) / 2`. -/

open WantedExt.Dynamics.FiniteKuramotoModel
open MathlibExt.Dynamics.TwoOscillatorKuramotoPhaseDiff

namespace MathlibExtTest.Dynamics.TwoOscillatorKuramotoPhaseDiff

/-- Phase difference and mean phase on distinct frequencies with nonzero coupling. -/
example (θ : ℝ → Fin 2 → ℝ)
    (hθ : ∀ t, HasDerivAt θ (kuramotoField 2 ![1, 2] 3 (θ t)) t) (t : ℝ) :
    HasDerivAt (fun s => θ s 0 - θ s 1) (-1 - 3 * Real.sin (θ t 0 - θ t 1)) t ∧
      HasDerivAt (fun s => (θ s 0 + θ s 1) / 2) (3 / 2) t := by
  have h := kuramotoField_twoOscillatorPhaseDiff ![1, 2] 3 θ hθ t
  norm_num at h
  exact h

end MathlibExtTest.Dynamics.TwoOscillatorKuramotoPhaseDiff
