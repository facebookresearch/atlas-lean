/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SampledEpidemicTree

/-!
# Tests for the sampled tree of an epidemic with age-dependent removal

* Contour order: the first infective precedes the infectives it infects; of two infectives
  infected by the same infective, the one infected later comes first, and so do its descendants.
* Branches toward the later tip: for two tips infected by the first infective, and for a tip
  infected by an earlier tip, the branch is the later tip's ancestor-or-self infected by their
  most recent common ancestor.
* Kernels: `U(0) = 1`, so the killing probability after a sample at time `t` is `1 / U(t)`, and
  `C(z) = 0` for `z ≤ 0`.
-/

open MeasureTheory Set Domains.Biology.Epidemiology.SampledEpidemicTree

namespace DomainsTest.Biology.Epidemiology.SampledEpidemicTree

/-! ### Contour order -/

/-- The first infective precedes the first infective it infects. -/
example : ContourPrecedes [] [0] := List.Lex.nil

/-- An infective precedes the infectives it infects. -/
example : ContourPrecedes [1] [0, 1] := List.Lex.cons List.Lex.nil

/-- Of the first two infectives infected by the first infective, the later one comes first. -/
example : ContourPrecedes [1] [0] := List.Lex.rel (by decide)

/-- The descendants of the later one also come before the earlier one. -/
example : ContourPrecedes [0, 1] [0] := List.Lex.rel (by decide)

/-- The earlier one does not precede the later one. -/
example : ¬ ContourPrecedes [0] [1] := by
  intro h
  cases h with
  | rel h => exact absurd h (by decide)

/-! ### Branches toward the later tip -/

/-- For the infectives `[1]` and `[0]` infected by the first infective, the branch toward `[0]` is
`[0]` itself. -/
example : branchToward [1] [0] = [0] := by
  have h : mrcaDepth [1] [0] = 1 := by
    classical
    unfold mrcaDepth
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    interval_cases n
    decide
  simp [branchToward, h]

/-- For a tip `[2]` and a tip `[0, 2]` that it infected, the branch toward `[0, 2]` is `[0, 2]`. -/
example : branchToward [2] [0, 2] = [0, 2] := by
  have h : mrcaDepth [2] [0, 2] = 1 := by
    classical
    unfold mrcaDepth
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    interval_cases n
    decide
  simp [branchToward, h]

/-- For the infectives `[1, 2]` and `[0, 2]` infected by `[2]`, the branch toward `[0, 2]` is
`[0, 2]`, a child of their most recent common ancestor `[2]`. -/
example : branchToward [1, 2] [0, 2] = [0, 2] := by
  have h : mrcaDepth [1, 2] [0, 2] = 1 := by
    classical
    unfold mrcaDepth
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    interval_cases n
    decide
  simp [branchToward, h]

/-- For `[0, 1]`, infected by `[1]`, and `[0]`, both descending from the first infective, the
branch toward `[0]` is `[0]`. -/
example : branchToward [0, 1] [0] = [0] := by
  have h : mrcaDepth [0, 1] [0] = 1 := by
    classical
    unfold mrcaDepth
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    interval_cases n
    decide
  simp [branchToward, h]

/-! ### Kernels -/

/-- `U(0) = 1`. -/
example (M : EpidemicModel) (W : ℝ → ℝ) : primitiveScale M W 0 = 1 := by
  simp [primitiveScale]

/-- The killing probability after a sample at the observation time is `1 / U(t)`. -/
example (M : EpidemicModel) (W : ℝ → ℝ) :
    killProb M W M.t = 1 / primitiveScale M W M.t := by
  simp [killProb, primitiveScale]

/-- `C(z) = 0` for `z ≤ 0`: no sampled infectious period ends at a nonpositive time. -/
example (M : EpidemicModel) (W : ℝ → ℝ) (z : ℝ) (hz : z ≤ 0) : convolvedScale M W z = 0 := by
  simp [convolvedScale, ENNReal.ofReal_of_nonpos hz]

/-- The epidemic is a probability measure. -/
example (M : EpidemicModel) : IsProbabilityMeasure (epidemicMeasure M) := inferInstance

end DomainsTest.Biology.Epidemiology.SampledEpidemicTree
