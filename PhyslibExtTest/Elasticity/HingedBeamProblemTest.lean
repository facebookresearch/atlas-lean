/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Elasticity.BeamModes
public import PhyslibExt.Elasticity.HingedBeamProblem

/-!
# Hinged unit beam checks

Concrete consumers of `PhyslibExt.Elasticity.HingedBeamProblem`: the sine mode `k = 1` at `a = 1`
and the mode `k = 3` at `a = 2` as solutions, their agreement with the simply supported mode of
`PhyslibExt.Elasticity.BeamModes` at `L = 1`, and two problems that have no solution of the stated
kind.

## i. Overview

These are elaboration and non-vacuity checks, not new results: a solution is accepted, and the
wrong initial shape or a wrong end condition is rejected.

## ii. Key results

- `PhyslibExtTest.Elasticity.HingedBeamProblem.sinMode_eq_beamMode`: the sine mode of the hinged
  unit beam is the simply supported beam mode of `BeamModes` with `EI = a ^ 4`, `ρA = 1`, `L = 1`.

## iii. Table of contents

- A. Accepted solutions
- B. Rejected data

## iv. References

- `PhyslibExt.Elasticity.HingedBeamProblem`
- `PhyslibExt.Elasticity.BeamModes`
-/

@[expose] public section

namespace PhyslibExtTest.Elasticity.HingedBeamProblem

open HingedBeam

/-! ## A. Accepted solutions -/

/-- The first sine mode at `a = 1` solves the problem with initial shape `sin (π x)`. -/
example : IsHingedBeamSolution 1 (fun x => Real.sin (1 * Real.pi * x))
    (fun x t => Real.sin (1 * Real.pi * x) * Real.cos (1 ^ 2 * Real.pi ^ 2 * 1 ^ 2 * t)) := by
  simpa using isHingedBeamSolution_sinMode 1 1

/-- The mode `k = 3` at `a = 2`. -/
example : IsHingedBeamSolution 2 (fun x => Real.sin (3 * Real.pi * x))
    (fun x t => Real.sin (3 * Real.pi * x) * Real.cos (3 ^ 2 * Real.pi ^ 2 * 2 ^ 2 * t)) := by
  simpa using isHingedBeamSolution_sinMode 2 3

/-- The sine mode of the hinged unit beam is the simply supported beam mode of `BeamModes` for
`EI = a ^ 4`, `ρA = 1` and `L = 1`, at its modal frequency. -/
lemma sinMode_eq_beamMode (a x t : ℝ) (k : ℕ+) :
    Real.sin (((k : ℕ) : ℝ) * Real.pi * x) *
        Real.cos (((k : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t) =
      BeamModes.beamMode k 1 (BeamModes.beamFreq (a ^ 4) 1 1 k) x t := by
  have hs : Real.sqrt (a ^ 4 / 1) = a ^ 2 := by
    rw [div_one, show a ^ 4 = (a ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sq_nonneg a)
  unfold BeamModes.beamMode BeamModes.beamFreq
  rw [hs, div_one]
  congr 2
  ring

/-! ## B. Rejected data -/

/-- The zero displacement does not have the initial shape `sin (π x)`: the initial condition
`y(x, 0) = f(x)` is part of the problem. -/
example (a : ℝ) :
    ¬ IsHingedBeamSolution a (fun x => Real.sin (Real.pi * x)) (fun _ _ => 0) := by
  rintro ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, h⟩
  have h2 := (h (1 / 2) ⟨by norm_num, by norm_num⟩).1
  simp only at h2
  have h3 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [h3, Real.sin_pi_div_two] at h2
  norm_num at h2

/-- A displacement that does not vanish at the end `x = 1` does not satisfy the hinged
condition, whatever the initial shape. -/
example (a : ℝ) (f : ℝ → ℝ) : ¬ IsHingedBeamSolution a f (fun x _ => x) := by
  rintro ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, h, -⟩
  have h2 := (h 1 one_pos).2.2.1
  simp at h2

end PhyslibExtTest.Elasticity.HingedBeamProblem
