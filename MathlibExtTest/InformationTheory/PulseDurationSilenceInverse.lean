/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PulseDurationSilenceInverse
import Mathlib.Tactic

open Real Finset InformationTheory

-- Silence probabilities exp(-5), exp(-8), exp(-10) at lags zero, one, two
-- certify rates 1 and 2 for one-slot and two-slot pulses respectively.
example (z : ℕ → ℝ) : let P := fun h : ℕ => if h=0 then exp (-5) else
        if h=1 then exp (-8) else exp (-10)
    (∀ h,exp (-(∑ j ∈ range 2,z j*(j+1+min h (j+1):ℕ)))=P h) → z 0=1 ∧ z 1=2 := by
  intro P fits
  have cert := pulse_duration_silence_inverse 2 P (fun h => by dsimp [P]; split_ifs <;> positivity)
    (by intro h hh; simp [P,show h≠0 by omega,show h≠1 by omega])
    (by norm_num [P,←Real.exp_nat_mul])
  have rates := (cert.1 z).mp fits
  constructor
  · convert rates 0 (by decide) using 1; norm_num [P]
  · convert rates 1 (by decide) using 1; norm_num [P]
