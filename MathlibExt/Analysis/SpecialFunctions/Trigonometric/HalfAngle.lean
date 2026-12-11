/-
Copyright (c) 2025 Auguste Poiroux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Auguste Poiroux, Chris Birkbeck
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/g/CohnElkies/AnotherIntegral/A/IntegralLemmas.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved
`Real.two_sub_two_cos_eq_four_sin_sq_half` here from
`MathlibExt/Geometry/SpherePacking/MagicFunction/Dim8/g/IntegralLemmas.lean`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A half-angle identity

For real `x`, `2 - 2 cos x = 4 sin (x / 2) ^ 2`.
-/

namespace Real

/-- The half-angle identity `2 - 2 cos x = 4 sin (x / 2) ^ 2`. -/
public lemma two_sub_two_cos_eq_four_sin_sq_half (x : ℝ) :
    (2 - 2 * Real.cos x : ℝ) = 4 * (Real.sin (x / 2)) ^ (2 : ℕ) := by
  rw [show (Real.sin (x / 2)) ^ (2 : ℕ) = 1 / 2 - Real.cos x / 2 from by
    simpa [pow_two, show (2 : ℝ) * (x / 2) = x from by ring] using
      Real.sin_sq_eq_half_sub (x := x / 2)]
  ring

end Real
