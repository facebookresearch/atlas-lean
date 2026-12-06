/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for path sums of time-inhomogeneous chains and uniform switching

* `μ₂` and `K₂`: two states with initial weights `2, 3` and step weights that differ between
  step `0` and the later steps, so that the tests see which step weight each step reads.
* The uniform switching kernel of `T = {0, 1}` among three states, with `ρ = 5` for single
  entries and `ρ = 2` for two steps of the forward vector, where `|T| = 2` gives
  `1 - ρ + |T| ρ = 3`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.MarkovChain.InhomogeneousPathSums

open MathlibExt.Probability.InhomogeneousPathSums

/-- Initial weights `2` and `3` on two states. -/
def μ₂ : Fin 2 → ℕ := ![2, 3]

/-- Step weights `![![1, 5], ![7, 11]]` at step `0` and `![![13, 17], ![19, 23]]` afterwards. -/
def K₂ (t : ℕ) (s s' : Fin 2) : ℕ :=
  if t = 0 then ![![1, 5], ![7, 11]] s s' else ![![13, 17], ![19, 23]] s s'

/-! ## Path weights -/

/-- The path `0, 1, 1` reads `K₀(0, 1) = 5` and then `K₁(1, 1) = 23`. -/
example : pathWeight μ₂ K₂ 2 ![0, 1, 1] = 2 * 5 * 23 := by decide

/-- Reading the step weights in the reverse order would give `2 * 17 * 11`. -/
example : pathWeight μ₂ K₂ 2 ![0, 1, 1] ≠ 2 * 17 * 11 := by decide

/-- A path of length `0` has its initial weight. -/
example : pathWeight μ₂ K₂ 0 ![1] = 3 := by decide

/-- The path `1, 0, 1` reads `K₀(1, 0) = 7` and `K₁(0, 1) = 17`. -/
example : pathWeight μ₂ K₂ 2 ![1, 0, 1] = 3 * 7 * 17 := by decide

/-! ## Forward vectors -/

example : forwardVec μ₂ K₂ 0 1 = 3 := by decide

/-- `α₁(1) = 2 * 5 + 3 * 11`. -/
example : forwardVec μ₂ K₂ 1 1 = 43 := by decide

/-- `α₁(0) = 2 * 1 + 3 * 7`. -/
example : forwardVec μ₂ K₂ 1 0 = 23 := by decide

/-- `α₂(0) = 23 * 13 + 43 * 19`; the step-`0` weights at the second step would give
`23 * 1 + 43 * 7 = 324`. -/
example : forwardVec μ₂ K₂ 2 0 = 1116 := by decide

example : forwardVec μ₂ K₂ 2 0 ≠ 324 := by decide

/-- The path sum over all `8` paths of length `2` ending in state `0` is `α₂(0)`. -/
example : ∑ x : Fin 3 → Fin 2, pathWeight μ₂ K₂ 2 x * (if x 2 = 0 then 1 else 0) = 1116 := by
  decide

/-! ## Uniform switching -/

/-- The set `T = {0, 1}` of three states. -/
def T₃ : Finset (Fin 3) := {0, 1}

example : switchKernel T₃ (5 : ℤ) 0 0 = 1 := by decide

example : switchKernel T₃ (5 : ℤ) 0 1 = 5 := by decide

example : switchKernel T₃ (5 : ℤ) 1 0 = 5 := by decide

/-- Moving out of `T` has weight `0`. -/
example : switchKernel T₃ (5 : ℤ) 0 2 = 0 := by decide

/-- Staying outside `T` also has weight `0`. -/
example : switchKernel T₃ (5 : ℤ) 2 2 = 0 := by decide

/-- Moving into `T` from outside is a switch. -/
example : switchKernel T₃ (5 : ℤ) 2 1 = 5 := by decide

example : switchCoeff (2 : ℤ) 3 0 = 0 := by decide

example : switchCoeff (2 : ℤ) 3 1 = 2 := by decide

/-- With `ρ = 2` and `w = 3`: `1 - ρ = -1`, `1 - ρ + w ρ = 5`, `c₂ = 2 (5 - 1) = 8`. -/
example : switchCoeff (2 : ℤ) 3 2 = 8 := by decide

/-- `c₃ = 2 (25 - 5 + 1) = 42`. -/
example : switchCoeff (2 : ℤ) 3 3 = 42 := by decide

/-- Two switching steps from `v = (1, 0, 0)` with `ρ = 2`: after one step `(1, 2, 0)`, after two
`(5, 4, 0)`. -/
example : forwardVec ![1, 0, 0] (fun _ => switchKernel T₃ (2 : ℤ)) 2 0 = 5 := by decide

example : forwardVec ![1, 0, 0] (fun _ => switchKernel T₃ (2 : ℤ)) 2 1 = 4 := by decide

example : forwardVec ![1, 0, 0] (fun _ => switchKernel T₃ (2 : ℤ)) 2 2 = 0 := by decide

/-- The closed form gives the same value: `(1 - ρ)² v(0) + c₂ ∑ v` with `|T| = 2`. -/
example : forwardVec ![1, 0, 0] (fun _ => switchKernel T₃ (2 : ℤ)) 2 0 =
    (1 - 2) ^ 2 * 1 + switchCoeff (2 : ℤ) 2 2 * 1 := by
  rw [forwardVec_switchKernel T₃ (2 : ℤ) ![1, 0, 0] (by decide) 2 0]
  decide

/-- The identity `(1 - ρ)ⁿ + w cₙ = (1 - ρ + w ρ)ⁿ` at `ρ = 2`, `w = 3`, `n = 3`. -/
example : (1 - 2 : ℤ) ^ 3 + ((3 : ℕ) : ℤ) * switchCoeff (2 : ℤ) 3 3 =
    (1 - 2 + ((3 : ℕ) : ℤ) * 2) ^ 3 :=
  pow_add_mul_switchCoeff (2 : ℤ) 3 3

/-- Both sides are `125`. -/
example : (1 - 2 : ℤ) ^ 3 + 3 * switchCoeff (2 : ℤ) 3 3 = 125 := by decide

/-- With `ρ = 3` and `w = 2`: `1 - ρ = -2`, `1 - ρ + w ρ = 4`, `c₂ = 3 (4 - 2) = 6`. -/
example : switchCoeff (3 : ℤ) 2 2 = 6 := by decide

end MathlibExtTest.Probability.MarkovChain.InhomogeneousPathSums
