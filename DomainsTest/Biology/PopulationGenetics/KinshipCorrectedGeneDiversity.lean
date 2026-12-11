/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for the kinship-corrected gene diversity estimator

Two equally frequent alleles have gene diversity `1/2`. Two individuals with weights `1/2` and
kinship matrix `!![1, 1/2; 1/2, 1]` have weighted mean kinship `3/4`, computed through
`weightedMeanKinship_eq_sum`. For one haploid individual the weighted mean kinship is `1` under
every class law, so the estimator is `none`. For one diploid individual whose two copies are in
different classes the weighted mean kinship is `1/2`; with one copy of each of two alleles the
estimator is `some 1`. -/

namespace DomainsTest.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity

open Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity

/-- Two equally frequent alleles: `1 - (1/4 + 1/4) = 1/2`. -/
example : populationGeneDiversity ![(1 / 2 : ℝ), 1 / 2] = 1 / 2 := by
  norm_num [populationGeneDiversity, Fin.sum_univ_two]

/-- Weights `1/2, 1/2` and kinship `1/2` between the two individuals:
`(1/4) (1 + 1/2 + 1/2 + 1) = 3/4`, through the double sum. -/
example : weightedMeanKinship ![(1 / 2 : ℝ), 1 / 2] !![1, 1 / 2; 1 / 2, 1] = 3 / 4 := by
  rw [weightedMeanKinship_eq_sum]
  norm_num [Fin.sum_univ_two]

/-- One individual with one copy. -/
abbrev haploid : Fin 1 → ℕ := fun _ => 1

/-- One individual with two copies. -/
abbrev diploid : Fin 1 → ℕ := fun _ => 2

private theorem sum_toReal_pmf {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a, (q a).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => q.apply_ne_top a), h]
  simp

private theorem haploid_copy_eq (c d : Copy haploid) : c = d := by
  rcases c with ⟨j, t⟩
  rcases d with ⟨k, u⟩
  obtain rfl : j = k := Subsingleton.elim j k
  obtain rfl : t = u := Subsingleton.elim t u
  rfl

/-- With a single copy, every class law puts it in its own class with probability `1`. -/
private theorem haploid_kinship (q : PMF (Copy haploid → Copy haploid)) (j k : Fin 1) :
    kinshipMatrix haploid q j k = 1 := by
  have hcopy : ∀ c d : Copy haploid, copyIBDProbability haploid q c d = 1 := by
    intro c d
    rw [haploid_copy_eq c d]
    simp only [copyIBDProbability, ite_true]
    exact sum_toReal_pmf q
  simp only [kinshipMatrix, hcopy]
  norm_num [haploid]

/-- Under the class law that puts every copy in its own class, two copies share a class exactly
when they are the same copy. -/
private theorem copyIBDProbability_pure_id {n : ℕ} (m : Fin n → ℕ) (c d : Copy m) :
    copyIBDProbability m (PMF.pure id) c d = if c = d then 1 else 0 := by
  unfold copyIBDProbability
  rw [Finset.sum_eq_single id]
  · simp [PMF.pure_apply]
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- One diploid individual whose two copies are in different classes: kinship `1/2`. -/
private theorem diploid_kinship (j k : Fin 1) :
    kinshipMatrix diploid (PMF.pure id) j k = 1 / 2 := by
  obtain rfl : j = k := Subsingleton.elim j k
  norm_num [kinshipMatrix, copyIBDProbability_pure_id, diploid]

private theorem half_bounds :
    ∀ i, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i ∧ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i ≤ 1 := by
  intro i
  fin_cases i <;> norm_num

private theorem half_sum : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
  norm_num [Fin.sum_univ_two]

private theorem one_bounds : ∀ k, 0 ≤ (![1] : Fin 1 → ℝ) k ∧ (![1] : Fin 1 → ℝ) k ≤ 1 := by
  intro k
  simp

private theorem one_sum : ∑ k, (![1] : Fin 1 → ℝ) k = 1 := by
  simp

/-- The `none` branch: one haploid individual has weighted mean kinship `1` under every class
law. -/
example (q : PMF (Copy haploid → Copy haploid))
    (μ : PMF ((Copy haploid → Copy haploid) × (Copy haploid → Fin 2)))
    (hIBD : IBDClassModel haploid ![1 / 2, 1 / 2] q μ) (a : Copy haploid → Fin 2) :
    kinshipCorrectedGeneDiversity 2 1 (by norm_num) (by norm_num) ![1 / 2, 1 / 2] half_bounds
      half_sum haploid (fun _ => Nat.one_pos) q μ hIBD (kinshipMatrix haploid q) rfl
      (fun j k => by rw [Subsingleton.elim j k])
      (fun j k => by rw [haploid_kinship q j k]; norm_num)
      ![1] one_bounds one_sum a = none := by
  have hρ : weightedMeanKinship ![1] (kinshipMatrix haploid q) = 1 := by
    rw [weightedMeanKinship_eq_sum]
    simp [haploid_kinship]
  simp only [kinshipCorrectedGeneDiversity, hρ, lt_irrefl, ite_false]

/-- The `some` branch: one diploid individual carrying one copy of each of two alleles, its copies
in different classes. The weighted mean kinship is `1/2` and both allele frequencies are `1/2`,
so the estimator is `(1 / (1 - 1/2)) (1 - 1/2) = 1`. -/
example (μ : PMF ((Copy diploid → Copy diploid) × (Copy diploid → Fin 2)))
    (hIBD : IBDClassModel diploid ![1 / 2, 1 / 2] (PMF.pure id) μ) :
    kinshipCorrectedGeneDiversity 2 1 (by norm_num) (by norm_num) ![1 / 2, 1 / 2] half_bounds
      half_sum diploid (fun _ => Nat.zero_lt_two) (PMF.pure id) μ hIBD
      (kinshipMatrix diploid (PMF.pure id)) rfl
      (fun j k => by rw [Subsingleton.elim j k])
      (fun j k => by rw [diploid_kinship j k]; norm_num)
      ![1] one_bounds one_sum (fun c => c.2) = some 1 := by
  have hρ : weightedMeanKinship ![1] (kinshipMatrix diploid (PMF.pure id)) = 1 / 2 := by
    rw [weightedMeanKinship_eq_sum]
    simp [diploid_kinship]
  have hfreq : ∀ i, linearAlleleFrequency diploid ![1] (fun c => c.2) i = 1 / 2 := by
    intro i
    simp [linearAlleleFrequency, alleleFraction, alleleIndicator, diploid]
  simp only [kinshipCorrectedGeneDiversity, hρ, hfreq]
  norm_num [Fin.sum_univ_two]

end DomainsTest.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity
