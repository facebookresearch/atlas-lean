/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.FitnessVarianceMutationSelectionBalance

/-!
# Tests for fitness variance at mutation–selection balance

A two-site instance with `s = (1/4, 1/3)`, `u = (1/100, 1/200)` and `ε = 1/10`,
exercising every part of `fitnessVariance_at_mutationSelectionBalance`.
-/

set_option linter.privateModule false

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.FitnessVarianceMutationSelectionBalance

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open Domains.Biology.StatisticalGenetics.FitnessVarianceMutationSelectionBalance
open MathlibExt.Biology.PopulationGenetics.MutationSelectionBalance

/-! ### A two-site instance (`s = (1/4, 1/3)`, `u = (1/100, 1/200)`, `ε = 1/10`) -/

private noncomputable def sTest : Fin 2 → ℝ := ![1/4, 1/3]

private noncomputable def uTest : Fin 2 → ℝ := ![1/100, 1/200]

private noncomputable def epsTest : ℝ := 1/10

private noncomputable def qTest : Fin 2 → unitInterval := fun i =>
  ⟨uTest i / (sTest i * (1 + uTest i)), by
    refine Set.mem_Icc.mpr ⟨?_, ?_⟩ <;> fin_cases i <;> norm_num [uTest, sTest]⟩

private lemma hsTest : ∀ i, 0 < sTest i ∧ sTest i ≤ 1 / 2 := by
  intro i
  fin_cases i <;> constructor <;> norm_num [sTest]

private lemma huTest : ∀ i, 0 < uTest i := by
  intro i
  fin_cases i <;> norm_num [uTest]

private lemma hepsTest : 0 < epsTest ∧ epsTest < 1 := by
  constructor <;> norm_num [epsTest]

private lemma hrareTest : ∀ i, uTest i ≤ epsTest * sTest i := by
  intro i
  fin_cases i <;> norm_num [uTest, sTest, epsTest]

private lemma hqTest : ∀ i, ((qTest i : unitInterval) : ℝ) < 1 := by
  intro i
  fin_cases i <;> norm_num [qTest, uTest, sTest]

private lemma hfixTest : ∀ i, diploidStep (sTest i) (2 * sTest i) (uTest i)
    ((qTest i : unitInterval) : ℝ) = ((qTest i : unitInterval) : ℝ) := by
  intro i
  fin_cases i <;>
    norm_num [diploidStep, selected, meanFitness, qTest, uTest, sTest]

private theorem hall :
    let U := ∑ i, uTest i
    let sMean := (∑ i, uTest i * sTest i) / U
    let V := fun i => variance (fun k : ℝ => 1 - sTest i * k) Bin(ℝ, 2, qTest i)
    let Vtotal := variance (fun k : Fin 2 → ℝ => 1 - ∑ i, sTest i * k i)
      (Measure.pi (fun i => Bin(ℝ, 2, qTest i)))
    (∀ i, ((qTest i : unitInterval) : ℝ) = uTest i / (sTest i * (1 + uTest i))) ∧
    (∀ (i : Fin 2) (x : unitInterval),
      variance (fun k : ℝ => 1 - sTest i * k) Bin(ℝ, 2, x) =
        2 * (x : ℝ) * (1 - (x : ℝ)) * sTest i ^ 2) ∧
    (∀ i, 0 ≤ 2 * uTest i * sTest i - V i
      ∧ 2 * uTest i * sTest i - V i ≤ 3 * uTest i ^ 2) ∧
    Vtotal = ∑ i, V i ∧
    (∑ i, 2 * uTest i * sTest i) = 2 * U * sMean ∧
    (∀ i, (2 * uTest i * sTest i) / uTest i = 2 * sTest i) ∧
    0 ≤ 2 * U * sMean - Vtotal ∧
    2 * U * sMean - Vtotal ≤ (3 / 2) * epsTest * (2 * U * sMean) :=
  fitnessVariance_at_mutationSelectionBalance uTest sTest qTest epsTest hsTest huTest
    hepsTest hrareTest hqTest hfixTest

/-! ### Equilibrium frequencies -/

/-- Site 0 sits at `q₀ = 4/101`. -/
example : ((qTest 0 : unitInterval) : ℝ) = 4 / 101 := by
  have h0 := hall.1 0
  rw [h0]
  norm_num [uTest, sTest]

/-- Site 1 sits at `q₁ = 1/67`. -/
example : ((qTest 1 : unitInterval) : ℝ) = 1 / 67 := by
  have h1 := hall.1 1
  rw [h1]
  norm_num [uTest, sTest]

/-! ### Per-site variance at any frequency -/

/-- At site 0 and frequency `x = 1/2`, fitness variance is `2·(1/2)·(1/2)·(1/4)²`. -/
example (x : unitInterval) (hx : (x : ℝ) = 1 / 2) :
    variance (fun k : ℝ => 1 - sTest 0 * k) Bin(ℝ, 2, x) = 1 / 32 := by
  rw [hall.2.1 0 x, hx]
  norm_num [sTest]

/-- At site 1 in equilibrium, variance is `2q₁(1 - q₁)s₁²`. -/
example : variance (fun k : ℝ => 1 - sTest 1 * k) Bin(ℝ, 2, qTest 1)
    = 2 * ((qTest 1 : unitInterval) : ℝ) * (1 - ((qTest 1 : unitInterval) : ℝ))
      * sTest 1 ^ 2 :=
  hall.2.1 1 (qTest 1)

/-! ### Per-site error bounds -/

/-- Site 0 leading variance is `2u₀s₀ = 1/200`, within `3u₀²` of the true variance. -/
example : 0 ≤ 2 * uTest 0 * sTest 0
      - variance (fun k : ℝ => 1 - sTest 0 * k) Bin(ℝ, 2, qTest 0)
    ∧ 2 * uTest 0 * sTest 0
      - variance (fun k : ℝ => 1 - sTest 0 * k) Bin(ℝ, 2, qTest 0)
      ≤ 3 * uTest 0 ^ 2 :=
  hall.2.2.1 0

/-- The site-0 interval is non-degenerate: `2u₀s₀ = 1/200` and `3u₀² = 3/10000`. -/
example : 2 * uTest 0 * sTest 0 = 1 / 200 ∧ 3 * uTest 0 ^ 2 = 3 / 10000 := by
  constructor <;> norm_num [uTest, sTest]

/-! ### Additivity across sites -/

/-- Total variance is the sum of the two site variances. -/
example : variance (fun k : Fin 2 → ℝ => 1 - ∑ i, sTest i * k i)
      (Measure.pi (fun i => Bin(ℝ, 2, qTest i)))
    = ∑ i, variance (fun k : ℝ => 1 - sTest i * k) Bin(ℝ, 2, qTest i) :=
  hall.2.2.2.1

/-! ### Leading term and per-mutation values -/

/-- The leading total is `∑ 2us = 1/120`. -/
example : (∑ i, 2 * uTest i * sTest i) = 1 / 120 := by
  rw [Fin.sum_univ_two]
  norm_num [uTest, sTest]

/-- The leading-term identity `∑ 2us = 2U s̄` on this instance. -/
example : (∑ i, 2 * uTest i * sTest i)
    = 2 * (∑ i, uTest i) * ((∑ i, uTest i * sTest i) / (∑ i, uTest i)) :=
  hall.2.2.2.2.1

/-- Total mutation rate `U = 3/200` and mean `s̄ = 5/18` are interior values. -/
example : (∑ i, uTest i) = 3 / 200 ∧ (∑ i, uTest i * sTest i) / (∑ i, uTest i)
    = 5 / 18 := by
  have hU : (∑ i, uTest i) = 3 / 200 := by
    rw [Fin.sum_univ_two]
    norm_num [uTest]
  refine ⟨hU, ?_⟩
  rw [hU]
  have hUS : (∑ i, uTest i * sTest i) = 1 / 240 := by
    rw [Fin.sum_univ_two]
    norm_num [uTest, sTest]
  rw [hUS]
  norm_num

/-- Stronger selection contributes more per mutation: `2s₀ = 1/2 < 2/3 = 2s₁`. -/
example : (2 * uTest 0 * sTest 0) / uTest 0 = 1 / 2
    ∧ (2 * uTest 1 * sTest 1) / uTest 1 = 2 / 3 := by
  have h0 := hall.2.2.2.2.2.1 0
  have h1 := hall.2.2.2.2.2.1 1
  rw [h0, h1]
  constructor <;> norm_num [sTest]

/-! ### Total error bounds -/

/-- The total leading variance exceeds the true total variance. -/
example : 0 ≤ 2 * (∑ i, uTest i) * ((∑ i, uTest i * sTest i) / (∑ i, uTest i))
    - variance (fun k : Fin 2 → ℝ => 1 - ∑ i, sTest i * k i)
      (Measure.pi (fun i => Bin(ℝ, 2, qTest i))) :=
  hall.2.2.2.2.2.2.1

/-- The total error is at most `(3/2)ε` times the leading total. -/
example : 2 * (∑ i, uTest i) * ((∑ i, uTest i * sTest i) / (∑ i, uTest i))
    - variance (fun k : Fin 2 → ℝ => 1 - ∑ i, sTest i * k i)
      (Measure.pi (fun i => Bin(ℝ, 2, qTest i)))
    ≤ (3 / 2) * epsTest
      * (2 * (∑ i, uTest i) * ((∑ i, uTest i * sTest i) / (∑ i, uTest i))) :=
  hall.2.2.2.2.2.2.2

/-- On this instance the relative error is at most `3ε/2 = 3/20`. -/
example : (3 / 2 : ℝ) * epsTest = 3 / 20 := by
  norm_num [epsTest]

end DomainsTest.Biology.StatisticalGenetics.FitnessVarianceMutationSelectionBalance
