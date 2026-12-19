/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.StormerVerletHarmonicOscillator
import MathlibExt.Analysis.Numerical.StormerVerlet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Störmer–Verlet harmonic oscillator checks

Consumers of `WantedExt.Physics.stormer_verlet_harmonic_oscillator`: its step is the velocity
Störmer–Verlet step `MathlibExt.Analysis.Numerical.stormerVerlet` for the acceleration
`q ↦ -ω² q`; one step for `ω = h = 1` from `(1, 0)`; and, for `ω = 1`, bounded orbits at `h = 1`
and an unbounded orbit at `h = 3`.
-/

open WantedExt.Physics

namespace PhyslibExtTest.Mechanics.StormerVerletHarmonicOscillator

/-- The step of `stormer_verlet_harmonic_oscillator` for `ω = 1` and step size `h`. -/
noncomputable def stepOne (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let vHalf := z.2 - (h / 2) * 1 ^ 2 * z.1
  let qNext := z.1 + h * vHalf
  (qNext, vHalf - (h / 2) * 1 ^ 2 * qNext)

-- The step of the theorem is main's velocity Störmer–Verlet step for `q'' = -ω² q`.
example (ω h : ℝ) (z : ℝ × ℝ) :
    MathlibExt.Analysis.Numerical.stormerVerlet (fun q : ℝ => -(ω ^ 2 * q)) h z =
      (let vHalf := z.2 - (h / 2) * ω ^ 2 * z.1
       let qNext := z.1 + h * vHalf
       (qNext, vHalf - (h / 2) * ω ^ 2 * qNext)) := by
  simp only [MathlibExt.Analysis.Numerical.stormerVerlet,
    MathlibExt.Analysis.Numerical.verletHalfVelocity, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

-- For `ω = h = 1`, one step sends `(1, 0)` to `(1/2, -3/4)`, and `v² + (3/4) q²` is `3/4` at both.
example : stepOne 1 (1, 0) = (1 / 2, -3 / 4) := by
  norm_num [stepOne]

example : (0 : ℝ) ^ 2 + 3 / 4 * 1 ^ 2 = (-3 / 4) ^ 2 + 3 / 4 * (1 / 2) ^ 2 := by
  norm_num

-- For `ω = 1` and `h = 1`, below the stability limit, every orbit is bounded.
example : ∀ z : ℝ × ℝ, Bornology.IsBounded (Set.range fun n : ℕ => (stepOne 1)^[n] z) :=
  (stormer_verlet_harmonic_oscillator 1 1 one_pos one_pos).2.2.1.mpr (by norm_num)

-- For `ω = 1` and `h = 3`, beyond it, some orbit is unbounded.
example : ¬ ∀ z : ℝ × ℝ, Bornology.IsBounded (Set.range fun n : ℕ => (stepOne 3)^[n] z) :=
  fun hb => absurd ((stormer_verlet_harmonic_oscillator 1 3 one_pos (by norm_num)).2.2.1.mp hb)
    (by norm_num)

end PhyslibExtTest.Mechanics.StormerVerletHarmonicOscillator
