/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/A_SpherePacking.lean` (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`, lines 52–54):
Copyright (c) OpenAI. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portion: `fullLinearProgram`.
-/

module

public import MathlibExt.Geometry.Spherical.CohnElkiesAdmissible

/-!
# The full Cohn–Elkies linear program

The infimum ranges over the entire admissible class; no attainment assumption is made.
Multiplication by the volume of a radius-half ball converts the quotient into the volume-density
normalization. This definition is independent of any claim about its high-dimensional asymptotics.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.PackingBounds

/-- The full Cohn–Elkies linear-programming bound in dimension `d`: the volume of a ball of radius
one half times the infimum of all admissible quotients. -/
def fullLinearProgram (d : ℕ) : ℝ :=
  CohnElkies.unitBallVolume d / (2 : ℝ) ^ d * sInf (fullQuotientSet d)

/-- The full program is bounded below by the reciprocal of `2 ^ d` in dimension `d`. -/
theorem inv_two_pow_le_fullLinearProgram (d : ℕ) : ((2 : ℝ) ^ d)⁻¹ ≤ fullLinearProgram d := by
  have hv : 0 < CohnElkies.unitBallVolume d := by unfold CohnElkies.unitBallVolume; positivity
  calc ((2 : ℝ) ^ d)⁻¹ = CohnElkies.unitBallVolume d / (2 : ℝ) ^ d *
        (CohnElkies.unitBallVolume d)⁻¹ := by field_simp
    _ ≤ fullLinearProgram d :=
      mul_le_mul_of_nonneg_left (inv_unitBallVolume_le_sInf_fullQuotientSet d) (by positivity)

/-- The full Cohn–Elkies objective is strictly positive in every dimension. -/
theorem fullLinearProgram_pos (d : ℕ) : 0 < fullLinearProgram d :=
  lt_of_lt_of_le (by positivity) (inv_two_pow_le_fullLinearProgram d)

/-- Each admissible function gives an upper bound on the program; this does not assert that the
infimum is attained. -/
theorem fullLinearProgram_le_of_admissible {d : ℕ} (f : FullAdmissible d) :
    fullLinearProgram d ≤ CohnElkies.unitBallVolume d / (2 : ℝ) ^ d * fullQuotient f := by
  apply mul_le_mul_of_nonneg_left (csInf_le (fullQuotientSet_bddBelow d) ⟨f, rfl⟩)
  unfold CohnElkies.unitBallVolume
  positivity

/-- In dimension zero the full program equals one: the unit ball has volume one and every
admissible quotient is one. -/
@[simp] theorem fullLinearProgram_zero : fullLinearProgram 0 = 1 := by
  simp [fullLinearProgram, CohnElkies.unitBallVolume, fullQuotientSet_zero]

end MathlibExt.Geometry.PackingBounds
