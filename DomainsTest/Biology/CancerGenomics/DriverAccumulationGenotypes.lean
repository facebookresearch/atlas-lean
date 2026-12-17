/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriverAccumulationGenotypes
import Mathlib.Tactic.NormNum

/-!
# Tests for the binary genotypes of the driver-accumulation Wright–Fisher model

The parameters `P₄` have `d = k = 2`, `u = 1/2` and `s = 1`, and the population `z₄` has two
genotypes, `00` and `10`, with `0` and `1` mutated drivers. The parents are chosen with
probabilities `1/3` and `2/3`, and their children reach the top class `2` with probabilities
`1/4` and `1/2`, so one offspring lies in the top class with probability `5/12`, not the value
`3/8` without the fitness weighting. The tests evaluate the genotype helpers, this probability
through `genotypeClassCounts_offspring`, and apply `map_genotypeClassCounts_pi` to `m = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
open WantedExt.Biology.DriverAccumulationWrightFisherWanted

namespace DomainsTest.Biology.CancerGenomics.DriverAccumulationGenotypes

/-! ### The genotype helpers -/

theorem driverCount_101 : driverCount 3 ![true, false, true] = 2 := by decide

/-- The error class caps the number of drivers at `k`. -/
theorem errorClass_101 : errorClass 3 1 ![true, false, true] = 1 := by decide

theorem histogram_example : histogram 2 3 ![0, 2, 0] = ![2, 0, 1] := by decide

/-! ### One offspring of a two-genotype population -/

/-- Two driver genes, cancer at two drivers, `u = 1/2`, `s = 1`. -/
noncomputable abbrev P₄ : Params :=
  ⟨2, 2, 1 / 2, 1, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num⟩

/-- The genotypes `00` and `10`. -/
noncomputable abbrev z₄ : Fin 2 → Fin P₄.d → Bool := ![![false, false], ![true, false]]

theorem driverCount_z₄ : ∀ a, driverCount P₄.d (z₄ a) < P₄.k := by decide

theorem genotypeClassCounts_z₄ : genotypeClassCounts P₄.d P₄.k 2 z₄ = ![1, 1, 0] := by decide

/-- A single top-class offspring. -/
noncomputable abbrev top₄ : Fin (P₄.k + 1) → ℕ := ![0, 0, 1]

theorem freq_z₄ : freq (![1, 1, 0] : Fin (P₄.k + 1) → ℕ) = ![1 / 2, 1 / 2, 0] := by
  funext j
  fin_cases j <;> simp [freq, Fin.sum_univ_succ] <;> norm_num

theorem classProb_z₄_top :
    classProb P₄ ![1 / 2, 1 / 2, 0] (Fin.last P₄.k) = 5 / 12 := by
  rw [classProb_last]
  simp only [relFitness, meanAbsoluteFitness, reachTopProb, binomTail]
  simp [Fin.sum_univ_succ]
  norm_num

/-- One offspring of `00` and `10` lies in the top class with probability `5/12`. -/
theorem offspring_top :
    (Measure.map (genotypeClassCounts P₄.d P₄.k 1)
        (Measure.pi fun _ : Fin 1 => genotypeOffspringLaw P₄ 2 z₄)) {top₄} =
      ENNReal.ofReal (5 / 12) := by
  rw [genotypeClassCounts_offspring P₄ 2 1 z₄ (by norm_num) (by norm_num) driverCount_z₄,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    nextGenLaw_apply P₄ 1 (by rw [genotypeClassCounts_z₄]; decide), genotypeClassCounts_z₄,
    freq_z₄, multinomialReal_eq_factorial_div (by simp [Fin.sum_univ_succ])]
  have h := classProb_z₄_top
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero] at h ⊢
  simp [top₄] at h ⊢
  rw [h]

/-- The fitness weighting matters: without it the probability would be `3/8`. -/
theorem offspring_top_ne_neutral :
    (Measure.map (genotypeClassCounts P₄.d P₄.k 1)
        (Measure.pi fun _ : Fin 1 => genotypeOffspringLaw P₄ 2 z₄)) {top₄} ≠
      ENNReal.ofReal (3 / 8) := by
  rw [offspring_top]
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 h
  norm_num at this

/-- With no offspring the class counts are `0`, the law of the empty next generation. -/
example : Measure.map (genotypeClassCounts P₄.d P₄.k 0)
      (Measure.pi fun _ : Fin 0 => genotypeOffspringLaw P₄ 2 z₄) =
    (nextGenLaw P₄ 0 (genotypeClassCounts P₄.d P₄.k 2 z₄)).toMeasure :=
  map_genotypeClassCounts_pi P₄ 2 0 z₄ (by norm_num) driverCount_z₄

end DomainsTest.Biology.CancerGenomics.DriverAccumulationGenotypes
