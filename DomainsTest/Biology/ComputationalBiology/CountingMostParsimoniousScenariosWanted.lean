/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import WantedExt.Biology.ComputationalBiology.CountingMostParsimoniousScenariosWanted

namespace WantedExt.Biology.ComputationalBiology.CountingMostParsimoniousScenarios

open MetaMathlibExt.BitstringEncoding

example : binaryStringOfList 3 [true, false, true] = ![true, false, true] := by
  funext j
  fin_cases j <;> rfl

example : medianCost ([false], [[false]]) (fun _ => false) = 0 := by
  decide

example : medianCost ([false], [[true]]) (fun _ => false) = 1 := by
  decide

example : weightValue (3, 1) = 3 / 2 := by
  norm_num [weightValue]

example : childCount [0, 0] 0 = 2 := by
  decide

example : childCount [0, 0] 1 = 0 := by
  decide

example : leafVertices [0, 0] = [1, 2] := by
  decide

private def unitWeightCode (_ : ℕ) : WeightCode := (1, 0)

open Classical in
example : atLeastThresholdDec unitWeightCode
    (bitEncode ((([false], [[false]]) : StarInstance),
      ((false, (1, 0)) : RationalCode))) = true := by
  simp [atLeastThresholdDec, StarInstance.WellFormed, IsOptimalMedian, medianCost, medianProduct,
    unitWeightCode, rationalValue, weightValue]
  refine ⟨fun _ => false, ?_⟩
  intro η
  calc
    hammingDist (binaryStringOfList 1 [false]) (fun _ => false) = 0 := by decide
    _ ≤ hammingDist (binaryStringOfList 1 [false]) η := Nat.zero_le _

example : IsValidGenome [(0, 1), (2, 3)] (fun _ => true) := by
  intro a b _ _ hab
  fin_cases a <;> fin_cases b <;> simp_all

example : ¬ IsValidGenome [(0, 1), (1, 2)] (fun _ => true) := by
  intro h
  have hconflict := h ⟨0, by decide⟩ ⟨1, by decide⟩ rfl rfl (by decide)
  simp at hconflict

end WantedExt.Biology.ComputationalBiology.CountingMostParsimoniousScenarios
