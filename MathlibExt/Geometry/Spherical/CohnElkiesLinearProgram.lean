/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/A_SpherePacking.lean`, lines 52–54 (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portion: `fullLinearProgram`.
-/

module

public import MathlibExt.Geometry.Spherical.CohnElkiesAdmissible

/-!
# The full Cohn–Elkies linear program

The infimum ranges over the entire admissible class; no attainment assumption is made.
Multiplication by `V_d · 2^{-d}`, where `V_d` is the volume of the unit ball of `ℝ^d`, converts
the quotient into the volume-density normalization. This definition is independent of any claim
about its high-dimensional asymptotics.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.PackingBounds

/-- The full Cohn–Elkies linear-programming bound in dimension `d`: `V_d · 2^{-d} · inf Q`, where
`V_d = unitBallVolume d` and the infimum runs over the quotients `Q(f) = fullQuotient f` of all
admissible functions `f`. -/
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

/-- Each admissible function `f` bounds the program: `B_d ≤ V_d · 2^{-d} · Q(f)`, where
`B_d = fullLinearProgram d`, `V_d = unitBallVolume d` and `Q(f) = fullQuotient f`. This does not
assert that the infimum is attained. -/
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
