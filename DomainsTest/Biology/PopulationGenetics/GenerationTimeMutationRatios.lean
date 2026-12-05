/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios
import Mathlib.Tactic.NormNum

/-! # Regression checks for generation time inferred from mutation-type ratios

Four mutation types with concrete parental-age effects: types `A` and `B`, whose expected ratio
is `2` exactly on the line `Gm = 30`, and types `C` and `D`, whose expected ratio on the line
`Gp = Gm` is `Gm / 10`. -/

namespace DomainsTest.Biology.PopulationGenetics.GenerationTimeMutationRatios

open MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios

/-- Type `A`: expected counts `Gp + 6` from the father and `3/10 * Gm + 3` from the mother. -/
noncomputable def typeA : ParentalAgeEffects := ⟨1, 6, 3 / 10, 3⟩

/-- Type `B`: expected counts `1/2 * Gp + 4` from the father and `1/10 * Gm + 2` from the
mother. -/
noncomputable def typeB : ParentalAgeEffects := ⟨1 / 2, 4, 1 / 10, 2⟩

/-- Type `C`: expected counts `Gp` and `Gm`, with no intercepts. -/
def typeC : ParentalAgeEffects := ⟨1, 0, 1, 0⟩

/-- Type `D`: expected count `10` from each parent, whatever the ages. -/
def typeD : ParentalAgeEffects := ⟨0, 10, 0, 10⟩

/-! ### The expected ratio and its linear constraint -/

/-- At ages `30` and `30` the expected counts of types `A` and `B` are `48` and `24`. -/
example : expectedCount typeA 30 30 = 48 ∧ expectedCount typeB 30 30 = 24 ∧
    expectedRatio typeA typeB 30 30 = 2 := by
  norm_num [expectedRatio, expectedCount, paternalMean, maternalMean, typeA, typeB]

/-- For `R = 2` the paternal coefficient `1 - 2 * (1/2)` vanishes, so the constraint is
`1/10 * Gm = 3`, the line `Gm = 30` whatever the paternal age: at ages `50` and `30` the
expected ratio is again `68 / 34 = 2`. -/
example : expectedRatio typeA typeB 50 30 = 2 := by
  rw [(generationTime_of_mutationTypeRatios.2.1 typeA typeB 2 50 30
    (by norm_num [expectedCount, paternalMean, maternalMean, typeB]))]
  norm_num [typeA, typeB]

/-- Away from that line the expected ratio is not `2`. -/
example : expectedRatio typeA typeB 30 20 ≠ 2 := by
  rw [Ne, generationTime_of_mutationTypeRatios.2.1 typeA typeB 2 30 20
    (by norm_num [expectedCount, paternalMean, maternalMean, typeB])]
  norm_num [typeA, typeB]

/-! ### The unique solution at a fixed age ratio -/

/-- With `R = 2` and `γ = 1`, the implied maternal age is `(2 * 6 - 9) / (1/10) = 30`. -/
example : impliedMaternalAge typeA typeB 2 1 = 30 := by
  norm_num [impliedMaternalAge, typeA, typeB]

/-- With `R = 2` and `γ = 1`, the constraint and `Gp = γ * Gm` hold exactly at `(30, 30)`. -/
example (Gp Gm : ℝ) :
    ((typeA.paternalSlope - 2 * typeB.paternalSlope) * Gp +
          (typeA.maternalSlope - 2 * typeB.maternalSlope) * Gm =
        2 * (typeB.paternalIntercept + typeB.maternalIntercept) -
          (typeA.paternalIntercept + typeA.maternalIntercept) ∧ Gp = 1 * Gm) ↔
      (Gm = 30 ∧ Gp = 30) := by
  rw [generationTime_of_mutationTypeRatios.2.2.1 typeA typeB 2 1 (by norm_num [typeA, typeB])]
  norm_num [impliedMaternalAge, typeA, typeB]

/-- Where the denominator `D` vanishes (`R = 13/6`, `γ = 1`), the implied maternal age is the junk
value `0`, and the ages `(0, 0)` do not give the ratio `13/6`: their expected ratio is `9/6`. -/
example : impliedMaternalAge typeA typeB (13 / 6) 1 = 0 ∧
    expectedRatio typeA typeB (1 * impliedMaternalAge typeA typeB (13 / 6) 1)
      (impliedMaternalAge typeA typeB (13 / 6) 1) ≠ 13 / 6 := by
  have h : impliedMaternalAge typeA typeB (13 / 6) 1 = 0 := by
    norm_num [impliedMaternalAge, typeA, typeB]
  refine ⟨h, ?_⟩
  rw [h]
  norm_num [expectedRatio, expectedCount, paternalMean, maternalMean, typeA, typeB]

/-! ### Incompatible implied ages -/

/-- On the line `Gp = Gm` the ratio of types `C` and `D` is `Gm / 10`, so `R' = 4` implies the
maternal age `40`. -/
example : impliedMaternalAge typeC typeD 4 1 = 40 ∧ expectedRatio typeC typeD 40 40 = 4 := by
  norm_num [impliedMaternalAge, expectedRatio, expectedCount, paternalMean, maternalMean, typeC,
    typeD]

/-- The ratios `2` of types `A` and `B` and `4` of types `C` and `D` imply the maternal ages `30`
and `40`, so no ages on the line `Gp = Gm` explain both. -/
example : ¬ ∃ Gm : ℝ, (1 * Gm, Gm) ∈ (Set.univ : Set (ℝ × ℝ)) ∧
    0 < expectedCount typeB (1 * Gm) Gm ∧ 0 < expectedCount typeD (1 * Gm) Gm ∧
    expectedRatio typeA typeB (1 * Gm) Gm = 2 ∧ expectedRatio typeC typeD (1 * Gm) Gm = 4 := by
  intro h
  have := (generationTime_of_mutationTypeRatios.2.2.2 typeA typeB typeC typeD 2 4 1 Set.univ
    (by norm_num [typeA, typeB]) (by norm_num [typeC, typeD]) h).1
  norm_num [impliedMaternalAge, typeA, typeB, typeC, typeD] at this

/-- The ratio `2` of types `A` and `B` implies the maternal age `30`, so no ages on the line
`Gp = Gm` with maternal age at most `25` explain it. -/
example : ¬ ∃ Gm : ℝ, (1 * Gm, Gm) ∈ {x : ℝ × ℝ | x.2 ≤ 25} ∧
    0 < expectedCount typeB (1 * Gm) Gm ∧ 0 < expectedCount typeB (1 * Gm) Gm ∧
    expectedRatio typeA typeB (1 * Gm) Gm = 2 ∧ expectedRatio typeA typeB (1 * Gm) Gm = 2 := by
  intro h
  have := (generationTime_of_mutationTypeRatios.2.2.2 typeA typeB typeA typeB 2 2 1
    {x : ℝ × ℝ | x.2 ≤ 25} (by norm_num [typeA, typeB]) (by norm_num [typeA, typeB]) h).2
  norm_num [impliedMaternalAge, typeA, typeB] at this

/-! ### Poisson counts -/

/-- The product of the four Poisson laws of the paternal and maternal counts of types `A` and
`B` at ages `30` and `30`, whose means are `36`, `12`, `19` and `5`. -/
noncomputable def countLaw : Measure ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((poissonMeasure (paternalMean typeA 30).toNNReal).prod
      (poissonMeasure (maternalMean typeA 30).toNNReal)).prod
    ((poissonMeasure (paternalMean typeB 30).toNNReal).prod
      (poissonMeasure (maternalMean typeB 30).toNNReal))

/-- Under `countLaw` the coordinates are independent Poisson counts with the model's means, so
they meet the hypotheses of the expected-count clause: the expected counts of types `A` and `B`
per generation are `48` and `24`, and the ratio of the expected counts is `2`. -/
example : ∫ ω, ((ω.1.1 + ω.1.2 : ℕ) : ℝ) ∂countLaw = 48 ∧
    ∫ ω, ((ω.2.1 + ω.2.2 : ℕ) : ℝ) ∂countLaw = 24 ∧
    (∫ ω, ((ω.1.1 + ω.1.2 : ℕ) : ℝ) ∂countLaw) / (∫ ω, ((ω.2.1 + ω.2.2 : ℕ) : ℝ) ∂countLaw) =
      2 := by
  obtain ⟨h₁, h₂, h⟩ := generationTime_of_mutationTypeRatios.1 typeA typeB 30 30 countLaw
    (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.2.2)
    (by norm_num [paternalMean, typeA]) (by norm_num [maternalMean, typeA])
    (by norm_num [paternalMean, typeB]) (by norm_num [maternalMean, typeB])
    (measurePreserving_fst.comp measurePreserving_fst).hasLaw
    (measurePreserving_snd.comp measurePreserving_fst).hasLaw
    (measurePreserving_fst.comp measurePreserving_snd).hasLaw
    (measurePreserving_snd.comp measurePreserving_snd).hasLaw
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁]
    norm_num [expectedCount, paternalMean, maternalMean, typeA]
  · rw [h₂]
    norm_num [expectedCount, paternalMean, maternalMean, typeB]
  · rw [h]
    norm_num [expectedRatio, expectedCount, paternalMean, maternalMean, typeA, typeB]

end DomainsTest.Biology.PopulationGenetics.GenerationTimeMutationRatios
