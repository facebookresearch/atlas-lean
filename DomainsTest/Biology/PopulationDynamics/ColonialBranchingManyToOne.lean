/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.ColonialBranchingManyToOne
import Mathlib.Tactic.NormNum

@[expose] public section

open Domains.Biology.ColonialBranching MeasureTheory
open scoped NNReal ENNReal

private noncomputable def family : BinaryTree (Set.Ioo (0 : ℝ) 1) :=
  .node ⟨1 / 3, by constructor <;> norm_num⟩ .nil
    (.node ⟨1 / 4, by constructor <;> norm_num⟩ .nil .nil)

-- A founder of mass 12 has terminal masses 4, 2 and 6. Only the middle address scores.
example : leafSum family 12 (fun u y => if u = [true, false] then y else 0) = 2 := by
  norm_num [family, leafSum]

example : spinalMean family 12 (fun u _ => if u = [true, false] then 1 else 0) = 1 / 6 := by
  norm_num [family, spinalMean]

-- The unweighted sum counts three leaves; biased sampling needs the reciprocal mass.
example : 12 * spinalMean family 12 (fun _ y => 1 / y) = 3 := by
  norm_num [family, spinalMean]

example : 12 * spinalMean family 12 (fun _ y => 1 / (y * family.numLeaves)) = 1 := by
  norm_num [family, spinalMean, BinaryTree.numLeaves]

-- With an endpoint split a zero-mass daughter contributes one to the count, zero to the spine.
example : (0 : ℝ) * (1 / 0) + 1 * (1 / 1) ≠ 2 := by norm_num

-- With two colonies the same zero driving paths isolate two distinct spinal drift corrections.
example (p : Dynamics) :
    ((flow p 0 1 [(true, fun _ => 1), (false, fun _ => 1)] (fun _ => 0)).map
        (fun c => c.2 1)) =
      [Real.exp (p.growth.val + p.noise.val ^ 2 - p.noise.val ^ 2 / 2),
       Real.exp (p.growth.val + p.noise.val ^ 2 * p.environment.val ^ 2 /
         (1 + p.environment.val ^ 2) - p.noise.val ^ 2 / 2)] := by
  simp [flow, List.ofFn_succ]

-- The zero-event probability detects the missing death clock of the marked colony.
example (p : Dynamics) (W : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure W] (t : ℝ≥0) :
    eventTerm p W (fun _ _ => 1) 0 0 t [(true, fun _ => 1)] (fun _ => 0) =
      ENNReal.ofReal (Real.exp (-p.fission.val * t)) := by
  simp [eventTerm]

example (p : Dynamics) (W : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure W] (t : ℝ≥0) :
    eventTerm p W (fun _ _ => 1) 0 0 t [(false, fun _ => 1)] (fun _ => 0) =
      ENNReal.ofReal (Real.exp (-(p.fission.val + p.death.val) * t)) := by
  simp [eventTerm]

-- Death is the only jump that leaves an empty list from one unmarked founder.
example (p : Dynamics) :
    jump p 0 [(false, fun _ => 3)] (fun L => if L.isEmpty then 1 else 0) =
      ENNReal.ofReal p.death.val := by
  simp [jump]

-- A marked founder of mass 4 splits at rate 1 into masses 1 and 3. Score only a marked
-- mass-one daughter: interchanging the two succession probabilities gives 3/4 instead.
example (p : Dynamics) :
    let θ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩
    let model := { p with fission := ⟨1, by norm_num⟩, share := ⟨Measure.dirac θ, inferInstance⟩ }
    jump model 0 [(true, fun _ => 4)] (fun L =>
      (L.map fun c => if c.1 = true ∧ c.2 0 = 1 then (1 : ℝ≥0∞) else 0).sum) =
        ENNReal.ofReal (1 / 4) := by
  norm_num [jump, ProbabilityMeasure.toMeasure]

example (p : Dynamics) (W : Measure C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (f : (ℝ≥0 → ℝ) → (ℝ≥0 → Measure ℝ) → ℕ → ℝ≥0∞) :
    pathPayoff p W t [] true f = 0 := by simp [pathPayoff]
