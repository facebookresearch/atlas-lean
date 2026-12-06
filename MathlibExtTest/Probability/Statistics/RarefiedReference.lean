/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RarefiedReference
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-! # Exact finite checks for the rarefied reference test -/

namespace RarefiedReference.Tests

private def contrast : Contrast (Fin 3) := ⟨{0}, 1, by decide⟩

-- The last category does not contribute to the observed minimum. Row totals are two and three.
private def counts : Fin 2 → Fin 3 → ℕ := ![![1, 1, 8], ![1, 2, 0]]

example : commonDepth (fun i ↦ contrast.total (counts i)) = 2 := by decide +kernel

example : frequencies ![(2 : Fin 3), 1, 2] 2 = 2 := by decide +kernel

-- Two of the three size-two subsets hit the target once; none hit it zero times.
example : drawProbability 3 2 2 1 = 2 / 3 ∧ drawProbability 3 2 2 0 = 0 := by decide +kernel

-- At census depth, the target frequency cannot change.
example : drawProbability 3 2 3 2 = 1 := by decide +kernel

private def groupScore (z : Fin 2 → ℕ) (y : Fin 2 → Bool) : ℚ :=
  ∑ i, if y i then (z i : ℚ) else 0

-- Distinct scores on the two orderings give p = 1/2; two tied scores give p = 1.
example : permutationPValue groupScore ![1, 2] ![false, true] = 1 / 2 ∧
    permutationPValue groupScore ![1, 1] ![false, true] = 1 := by decide +kernel

-- Row one gives one target for certain. Row two gives two targets in one of its three
-- possible draws. Only that ordering rejects; reversing the labels never rejects.
example : contrast.permutationTest counts ![false, true] groupScore (1 / 2) = some (1 / 3) ∧
    contrast.permutationTest counts ![true, false] groupScore (1 / 2) = some 0 := by decide +kernel

-- A zero retained total in even one row is not repaired by a large count outside the set.
example : contrast.permutationTest ![![0, 0, 9], ![1, 2, 0]] ![false, true] groupScore (1 / 2) =
    none := by decide +kernel

-- One original draw has probability 1/4 of being the target, but probability 1/2 of
-- being in the augmented set. The target share is 1/2, not the mean observed ratio 1/4.
private noncomputable def profile : PMF (Fin 3) :=
  PMF.ofFintype (fun a : Fin 3 ↦ ENNReal.ofReal (![1 / 4, 1 / 4, 1 / 2] a)) (by
    norm_num [Fin.sum_univ_succ, ← ENNReal.ofReal_add])

private theorem profile_mass (a : Fin 3) : (profile a).toReal = ![1 / 4, 1 / 4, 1 / 2] a := by
  fin_cases a <;> norm_num [profile, PMF.ofFintype_apply]

example : (contrast.targetShare profile : ℝ) = 1 / 2 := by
  norm_num [Contrast.targetShare, setMass, Contrast.augmented, contrast, profile_mass,
    Finset.sum_insert]

example : multinomialMean profile 1 (fun x ↦ (x contrast.target : ℝ) / max 1 (contrast.total x))
    = 1 / 4 := by
  norm_num [multinomialMean_single_draw, Contrast.total_eq, contrast, profile_mass,
    Fin.sum_univ_succ]

example : multinomialMean profile 1 (fun x ↦ if 0 < contrast.total x then 1 else 0) = 1 / 2 := by
  norm_num [multinomialMean_single_draw, Contrast.total_eq, contrast, profile_mass,
    Fin.sum_univ_succ]

-- Positive reference mass and the joint null coexist with nonconstant traits and depths.
example {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (y : Ω → T) (n : Ω → ℕ) :
    contrast.IsReference μ (fun _ ↦ profile) y ∧ contrast.JointNull μ (fun _ ↦ profile) y n := by
  refine ⟨⟨Filter.Eventually.of_forall fun _ ↦ ?_, ProbabilityTheory.indepFun_const_left _ _⟩,
    ProbabilityTheory.indepFun_const_left _ _⟩
  norm_num [contrast, setMass, profile_mass]

end RarefiedReference.Tests
