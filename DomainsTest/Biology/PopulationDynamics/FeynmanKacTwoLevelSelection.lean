/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.FeynmanKacTwoLevelSelection
import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TwoLevelSelection
open scoped NNReal

-- No fitness tilt changes the ordinary marginal law of the process.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → unitInterval) (t : ℝ≥0) :
    selectedLaw P (fun _ => 0) X t = P.map (X t) := by
  simp [selectedLaw, pathPotential, tilted_const]

-- Fixation suppresses the diffusion generator at either endpoint.
example (ω σ : ℝ) (f : ℝ → ℝ) : withinGenerator ω σ f 0 = 0 ∧ withinGenerator ω σ f 1 = 0 := by
  simp [withinGenerator, MathlibExt.Biology.PopulationGenetics.Diffusion.generator]

-- At time zero no boundary mass has yet been lost, also for two unequal death rates.
example (p a b : ℝ) : boundaryZeroShare p a b 0 = p := by simp [boundaryZeroShare]

-- A bounded measurable fitness can vanish on every particle grid yet distinguish two
-- atoms of a limiting law. For equal masses at 0 and irrational a, with observable x,
-- the covariance with the irrationality indicator is a/4 instead of zero.
open Classical in
example {a : ℝ} (ha : Irrational a) :
    let r : ℝ → ℝ := fun x => if Irrational x then 1 else 0
    (∀ i n : ℕ, r ((i : ℝ) / n) = 0) ∧
      (r 0 * 0 + r a * a) / 2 - ((0 + a) / 2) * ((r 0 + r a) / 2) = a / 4 := by
  dsimp only
  constructor
  · intro i n
    have hq : ¬ Irrational ((i : ℝ) / n) := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using ((i : ℚ) / n).not_irrational
    simp [hq]
  · simp only [not_irrational_zero, if_false, ha, if_true, zero_mul, one_mul, zero_add]
    ring
