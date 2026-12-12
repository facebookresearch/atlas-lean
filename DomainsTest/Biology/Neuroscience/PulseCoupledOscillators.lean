/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PulseCoupledOscillators

/-!
# Tests for the pulse-coupled oscillator model

The inverse state function fixes `0`, and a population whose phases are all `1` fires as one
group and resets to `0`.
-/

namespace PulseCoupledOscillatorsTest

open WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted

/-- The inverse `g` of a state function fixes `0`, since `f 0 = 0` and `g (f 0) = 0`. -/
example (f g : ℝ → ℝ) (hfg : StateFunction f g) : g 0 = 0 := by
  have h := hfg.g_f 0 ⟨le_rfl, zero_le_one⟩
  rwa [hfg.map_zero] at h

/-- When every phase is `1`, all oscillators fire together and reset to `0`. -/
example (f g : ℝ → ℝ) (s : ℕ → ℝ) : fire (N := 2) f g s (fun _ => 1) = fun _ => 0 := by
  funext i
  simp [fire]

end PulseCoupledOscillatorsTest
