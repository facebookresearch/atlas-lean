/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for genetic susceptibility from monozygotic twin concordance

For the penetrances `(0, 1/2, 1/4)` of three genotypes, the susceptible genotypes are the last
two, with mean penetrance `3/8`, penetrance variance `1/64` and susceptible fraction `2/3`; in
every monozygotic twin model with these penetrances the co-twin recurrence risk is
`3/8 + (1/64) / (3/8) = 5/12` and the twin's risk is `1/4`. With no susceptible genotype the mean
and the variance take the value `0`, with no genotype the susceptible fraction takes the value
`0`, and when `μ(B)` is `0` or `∞` the co-twin recurrence risk takes the value `0`; equal
penetrances have variance `0`. The boundary example of the main theorem at `t = 1/10` gives a
model whose mean penetrance is half its co-twin recurrence risk, in which the susceptible fraction
is `1`.
-/

open Finset MeasureTheory Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility

namespace DomainsTest.Biology.StatisticalGenetics.TwinConcordanceSusceptibility

private noncomputable def pen : Fin 3 → ℝ := ![0, 1 / 2, 1 / 4]

private lemma susceptibleGenotypes_pen : susceptibleGenotypes pen = {1, 2} := by
  ext i
  fin_cases i <;> norm_num [susceptibleGenotypes, pen]

private lemma meanPenetrance_pen : meanPenetrance pen = 3 / 8 := by
  rw [meanPenetrance, susceptibleGenotypes_pen]
  norm_num [pen]

example : penetranceVariance pen = 1 / 64 := by
  rw [penetranceVariance, meanPenetrance_pen, susceptibleGenotypes_pen]
  norm_num [pen]

example : susceptibleFraction pen = 2 / 3 := by
  rw [susceptibleFraction, susceptibleGenotypes_pen]
  norm_num

-- With no susceptible genotype, the mean and the variance take the value `0`.
example : meanPenetrance (fun _ : Fin 2 => (0 : ℝ)) = 0 := by
  simp [meanPenetrance, susceptibleGenotypes]

example : penetranceVariance (fun _ : Fin 2 => (0 : ℝ)) = 0 := by
  simp [penetranceVariance, susceptibleGenotypes]

-- With no genotype, the susceptible fraction takes the value `0`.
example : susceptibleFraction (fun _ : Fin 0 => (0 : ℝ)) = 0 := by
  simp [susceptibleFraction]

-- When `μ(B)` is `0` or `∞`, the co-twin recurrence risk takes the value `0`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Set Ω)
    (hB : μ B = 0 ∨ μ B = ⊤) : coTwinRecurrenceRisk μ A B = 0 := by
  rw [coTwinRecurrenceRisk, ProbabilityTheory.cond_eq_zero.mpr hB.symm, measureReal_def]
  simp

-- Equal penetrances have variance `0`.
example : penetranceVariance (fun _ : Fin 4 => (1 / 3 : ℝ)) = 0 := by
  simp [penetranceVariance, meanPenetrance, susceptibleGenotypes]

-- In every monozygotic twin model with the penetrances `pen`, `x' = 5/12` and `P(D) = 1/4`.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → Fin 3} {A B : Set Ω}
    (h : IsMonozygoticTwinModel μ g A B pen) :
    coTwinRecurrenceRisk μ A B = 5 / 12 ∧ μ.real A = 1 / 4 := by
  have hG : (susceptibleGenotypes pen).Nonempty := by
    rw [susceptibleGenotypes_pen]
    exact insert_nonempty _ _
  obtain ⟨⟨-, hA, -⟩, -, -, -, hx', -⟩ :=
    penetranceVariance_identity_and_susceptibleFraction.1 h hG
  refine ⟨?_, ?_⟩
  · rw [hx', penetranceVariance, meanPenetrance_pen, susceptibleGenotypes_pen]
    norm_num [pen]
  · rw [hA, Fin.sum_univ_three]
    norm_num [pen]

-- The boundary example at `t = 1/10`: a model whose mean penetrance is half its co-twin
-- recurrence risk, in which the susceptible fraction is `1`.
example : ∃ ν : Measure (Fin 3 × Bool × Bool),
    IsMonozygoticTwinModel ν Prod.fst {ω | ω.2.1} {ω | ω.2.2}
      ![1 / 10, 1 / 10, (4 + 3 * √2) * (1 / 10)] ∧
    meanPenetrance ![(1 : ℝ) / 10, 1 / 10, (4 + 3 * √2) * (1 / 10)] =
      coTwinRecurrenceRisk ν {ω | ω.2.1} {ω | ω.2.2} / 2 ∧
    susceptibleFraction ![(1 : ℝ) / 10, 1 / 10, (4 + 3 * √2) * (1 / 10)] = 1 := by
  have h2 : (4 + 3 * √2) * (1 / 10 : ℝ) ≤ 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  obtain ⟨ν, hν, hcard, -, -, hhalf, -⟩ :=
    penetranceVariance_identity_and_susceptibleFraction.{0, 0}.2 (1 / 10) (by norm_num) h2
  refine ⟨ν, hν, hhalf, ?_⟩
  rw [susceptibleFraction, hcard, Fintype.card_fin]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.TwinConcordanceSusceptibility
