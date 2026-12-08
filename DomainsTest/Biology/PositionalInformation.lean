/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PositionalInformation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Tests for the positional-information densities and approximations

The linearized positional error is `0` where the mean profile is flat (the division
convention), and is the noise over the slope for an affine profile. A zero conditional density
has zero marginal density and zero information integral.
-/

open MeasureTheory
open WantedExt.Biology.PositionalInformationWanted

namespace DomainsTest.Biology.PositionalInformation

/-- A flat mean profile has zero derivative, so the positional error is `0` by convention. -/
example (c : ℝ) (noise : ℝ → ℝ) (x : ℝ) : positionalError (fun _ => c) noise x = 0 := by
  simp [positionalError]

/-- More generally, the positional error is `0` wherever the mean profile's derivative is `0`. -/
example (mean noise : ℝ → ℝ) (x : ℝ) (h : deriv mean x = 0) :
    positionalError mean noise x = 0 := by
  simp [positionalError, h]

/-- For the affine profile `2 x + 1` the positional error is the noise over the slope `2`. -/
example (σ x : ℝ) : positionalError (fun y => 2 * y + 1) (fun _ => σ) x = σ / 2 := by
  have h : deriv (fun y : ℝ => 2 * y + 1) x = 2 := by
    have := (((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)).deriv
    simpa using this
  norm_num [positionalError, h]

/-- A zero conditional density has zero marginal density. -/
example (k : ℕ) (L : ℝ) (pX : ℝ → ℝ) (g : Fin k → ℝ) :
    marginalDensity k L pX (fun _ _ => 0) g = 0 := by
  simp [marginalDensity]

/-- A zero prior density gives a zero information integral. -/
example (k : ℕ) (L : ℝ) (pCond : ℝ → (Fin k → ℝ) → ℝ) :
    densityInformation k L (fun _ => 0) pCond = 0 := by
  simp [densityInformation]

end DomainsTest.Biology.PositionalInformation
