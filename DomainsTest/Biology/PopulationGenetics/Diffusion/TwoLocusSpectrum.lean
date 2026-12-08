/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSpectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-locus frequency spectrum and its composite likelihood

* The linkage disequilibrium in coordinates, at a point of linkage equilibrium.
* The sampling probabilities of `twoLocusSpectrum` at small samples, which pin the convention
  that `i`, `j` and `k` count `AB`, `Ab` and `aB` (frequencies `x 0`, `x 1` and `x 2`) and the
  rest `ab`; the spectrum vanishes when `i + j + k > n`.
* Non-vacuity of `SolvesHillRobertsonEquation`: for constant `ν ≠ 0`, the density
  `exp ((ρ / 2 - 6 / ν) τ)`, constant in the frequencies, solves the equation, which checks the
  drift terms (`-3 / ν` each) and the recombination term (`ρ / 2`).
* The likelihoods: one entry, and one bin.
* The maximum-likelihood mutation rate on an example, and the two hypotheses of
  `isMaxOn_binLikelihood_iff`: without either of them every rate can maximize the likelihood.
-/

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.TwoLocusSpectrum

open Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSpectrum
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq)
open MetaMathlibExt (partialDeriv)
open scoped NNReal

/-! ### Linkage disequilibrium and sampling -/

-- At equal haplotype frequencies `1 / 4` the loci are in linkage equilibrium.
example : linkageDiseq (haplotypeFreq fun _ => 1 / 4) = 0 := by
  rw [linkageDiseq_haplotypeFreq]
  norm_num

-- Two haplotypes, one `AB` and one `Ab`: probability `2 x_AB x_Ab`.
example (x : Fin 3 → ℝ) :
    ProbabilityTheory.multinomialReal 2 (haplotypeFreq x) (haplotypeCounts 2 1 1 0) =
      2 * x 0 * x 1 := by
  simp [ProbabilityTheory.multinomialReal, haplotypeCounts, haplotypeFreq, Fintype.sum_prod_type,
    Fintype.prod_prod_type, Nat.multinomial]
  ring

-- One haplotype, `aB`: probability `x_aB`; and one haplotype, `ab`: probability `x_ab`.
example (x : Fin 3 → ℝ) :
    ProbabilityTheory.multinomialReal 1 (haplotypeFreq x) (haplotypeCounts 1 0 0 1) = x 2 := by
  simp [ProbabilityTheory.multinomialReal, haplotypeCounts, haplotypeFreq, Fintype.sum_prod_type,
    Fintype.prod_prod_type, Nat.multinomial]

example (x : Fin 3 → ℝ) :
    ProbabilityTheory.multinomialReal 1 (haplotypeFreq x) (haplotypeCounts 1 0 0 0) =
      1 - x 0 - x 1 - x 2 := by
  simp [ProbabilityTheory.multinomialReal, haplotypeCounts, haplotypeFreq, Fintype.sum_prod_type,
    Fintype.prod_prod_type, Nat.multinomial]

-- No sample of two haplotypes has three of them.
example (φ : (Fin 3 → ℝ) → ℝ) : twoLocusSpectrum φ 2 1 1 1 = 0 :=
  twoLocusSpectrum_of_lt φ (by norm_num)

/-! ### A solution of the two-locus diffusion equation -/

private theorem add_smul_single_eq_update (x : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    x + t • Pi.single i (1 : ℝ) = Function.update x i (x i + t) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

private theorem partialDeriv_eq_deriv_update (g : (Fin 3 → ℝ) → ℝ) (i : Fin 3)
    (x : Fin 3 → ℝ) :
    partialDeriv g i x = deriv (fun s => g (Function.update x i s)) (x i) := by
  simp only [MetaMathlibExt.partialDeriv, add_smul_single_eq_update]
  exact (deriv_comp_const_add (fun s => g (Function.update x i s)) (x i) 0).trans
    (by rw [add_zero])

-- The drift terms on a density constant in the frequencies.
private theorem partialDeriv_partialDeriv_diag (ν c : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv (partialDeriv (fun y => y i * (1 - y i) / ν * c) i) i x = -2 / ν * c := by
  have hin : partialDeriv (fun y : Fin 3 → ℝ => y i * (1 - y i) / ν * c) i =
      fun z => (1 - 2 * z i) / ν * c := by
    funext z
    rw [partialDeriv_eq_deriv_update]
    simp only [Function.update_self]
    have h : HasDerivAt (fun s : ℝ => s * (1 - s) / ν * c)
        ((1 * (1 - z i) + z i * -1) / ν * c) (z i) :=
      (((hasDerivAt_id' (z i)).mul ((hasDerivAt_id' (z i)).const_sub 1)).div_const ν).mul_const c
    rw [h.deriv]
    ring
  rw [hin, partialDeriv_eq_deriv_update]
  simp only [Function.update_self]
  have h : HasDerivAt (fun s : ℝ => (1 - 2 * s) / ν * c) (-(2 * 1) / ν * c) (x i) :=
    ((((hasDerivAt_id' (x i)).const_mul 2).const_sub 1).div_const ν).mul_const c
  rw [h.deriv]
  ring

private theorem partialDeriv_partialDeriv_offdiag (ν c : ℝ) {i j : Fin 3} (hij : i ≠ j)
    (x : Fin 3 → ℝ) :
    partialDeriv (partialDeriv (fun y => y i * y j / ν * c) j) i x = 1 / ν * c := by
  have hin : partialDeriv (fun y : Fin 3 → ℝ => y i * y j / ν * c) j =
      fun z => z i / ν * c := by
    funext z
    rw [partialDeriv_eq_deriv_update]
    simp only [Function.update_self, Function.update_of_ne hij]
    have h : HasDerivAt (fun s : ℝ => z i * s / ν * c) (z i * 1 / ν * c) (z j) :=
      (((hasDerivAt_id' (z j)).const_mul (z i)).div_const ν).mul_const c
    rw [h.deriv]
    ring
  rw [hin, partialDeriv_eq_deriv_update]
  simp only [Function.update_self]
  have h : HasDerivAt (fun s : ℝ => s / ν * c) (1 / ν * c) (x i) :=
    ((hasDerivAt_id' (x i)).div_const ν).mul_const c
  exact h.deriv

-- The recombination term on a density constant in the frequencies: `∂₁D - ∂₂D - ∂₃D = 1`.
private theorem recombination_term (c : ℝ) (x : Fin 3 → ℝ) :
    partialDeriv (fun y => linkageDiseq (haplotypeFreq y) * c) 0 x -
      partialDeriv (fun y => linkageDiseq (haplotypeFreq y) * c) 1 x -
      partialDeriv (fun y => linkageDiseq (haplotypeFreq y) * c) 2 x = c := by
  simp only [linkageDiseq_haplotypeFreq, partialDeriv_eq_deriv_update]
  have h0 : HasDerivAt (fun s : ℝ => (s * (1 - s - x 1 - x 2) - x 1 * x 2) * c)
      ((1 * (1 - x 0 - x 1 - x 2) + x 0 * -1) * c) (x 0) :=
    ((((hasDerivAt_id' (x 0)).mul ((((hasDerivAt_id' (x 0)).const_sub 1).sub_const
      (x 1)).sub_const (x 2))).sub_const (x 1 * x 2)).mul_const c)
  have h1 : HasDerivAt (fun s : ℝ => (x 0 * (1 - x 0 - s - x 2) - s * x 2) * c)
      ((x 0 * -1 - 1 * x 2) * c) (x 1) :=
    (((((hasDerivAt_id' (x 1)).const_sub (1 - x 0)).sub_const (x 2)).const_mul (x 0)).sub
      ((hasDerivAt_id' (x 1)).mul_const (x 2))).mul_const c
  have h2 : HasDerivAt (fun s : ℝ => (x 0 * (1 - x 0 - x 1 - s) - x 1 * s) * c)
      ((x 0 * -1 - x 1 * 1) * c) (x 2) :=
    ((((hasDerivAt_id' (x 2)).const_sub (1 - x 0 - x 1)).const_mul (x 0)).sub
      ((hasDerivAt_id' (x 2)).const_mul (x 1))).mul_const c
  have e0 : (fun s => (Function.update x 0 s 0 * (1 - Function.update x 0 s 0 -
      Function.update x 0 s 1 - Function.update x 0 s 2) -
      Function.update x 0 s 1 * Function.update x 0 s 2) * c) =
      fun s : ℝ => (s * (1 - s - x 1 - x 2) - x 1 * x 2) * c := by
    funext s
    simp
  have e1 : (fun s => (Function.update x 1 s 0 * (1 - Function.update x 1 s 0 -
      Function.update x 1 s 1 - Function.update x 1 s 2) -
      Function.update x 1 s 1 * Function.update x 1 s 2) * c) =
      fun s : ℝ => (x 0 * (1 - x 0 - s - x 2) - s * x 2) * c := by
    funext s
    simp
  have e2 : (fun s => (Function.update x 2 s 0 * (1 - Function.update x 2 s 0 -
      Function.update x 2 s 1 - Function.update x 2 s 2) -
      Function.update x 2 s 1 * Function.update x 2 s 2) * c) =
      fun s : ℝ => (x 0 * (1 - x 0 - x 1 - s) - x 1 * s) * c := by
    funext s
    simp
  simp only [Function.update_self] at *
  rw [e0, e1, e2, h0.deriv, h1.deriv, h2.deriv]
  ring

-- The operator on a density constant in the frequencies.
private theorem hillRobertsonOperator_const (ν ρ c : ℝ) (x : Fin 3 → ℝ) :
    hillRobertsonOperator ν ρ (fun _ => c) x = (ρ / 2 - 6 / ν) * c := by
  simp only [hillRobertsonOperator, partialDeriv_partialDeriv_diag, recombination_term]
  have hoff : ∀ i : Fin 3, ∀ j ∈ Finset.Ioi i,
      partialDeriv (partialDeriv (fun y => y i * y j / ν * c) j) i x = 1 / ν * c :=
    fun i j hj => partialDeriv_partialDeriv_offdiag ν c (Finset.mem_Ioi.1 hj).ne x
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hoff i)]
  simp only [Finset.sum_const, Fin.sum_univ_three, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin]
  have h0 : (Finset.Ioi (0 : Fin 3)).card = 2 := by decide
  have h1 : (Finset.Ioi (1 : Fin 3)).card = 1 := by decide
  have h2 : (Finset.Ioi (2 : Fin 3)).card = 0 := by decide
  rw [h0, h1, h2]
  push_cast
  ring

-- For constant `ν ≠ 0`, `exp ((ρ / 2 - 6 / ν) τ)` solves the two-locus diffusion equation at
-- every time.
example (ν ρ : ℝ) :
    SolvesHillRobertsonEquation (fun _ => ν) ρ Set.univ
      (fun τ _ => Real.exp ((ρ / 2 - 6 / ν) * τ)) := by
  intro τ _
  refine ⟨contDiffOn_const, fun x _ _ => ?_⟩
  rw [hillRobertsonOperator_const]
  have := ((hasDerivAt_id' τ).const_mul (ρ / 2 - 6 / ν)).exp
  convert this using 1
  ring

/-! ### Likelihoods -/

-- One entry of mean `1` observed `0` times.
example : binLikelihood (fun _ : Fin 1 => (1 : ℝ≥0)) (fun _ => 0) = Real.exp (-1) := by
  simp [binLikelihood_eq]

-- One bin.
example {ι : Type*} [Fintype ι] (M : ι → ℝ≥0) (D : ι → ℕ) :
    compositeLikelihood (fun _ : Unit => M) (fun _ => D) = binLikelihood M D := by
  simp [compositeLikelihood]

/-! ### The maximum-likelihood mutation rate -/

-- With model spectrum `(1, 3)` at `θ = 1` and observed counts `(2, 2)`, the rate `1` is the
-- maximum-likelihood rate, `2` is not.
private theorem sqrt_example :
    NNReal.sqrt ((∑ i, ((![2, 2] : Fin 2 → ℕ) i : ℝ≥0)) / ∑ i, (![1, 3] : Fin 2 → ℝ≥0) i) = 1 := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

example : IsMaxOn (fun t : ℝ≥0 => binLikelihood (fun i => t ^ 2 * (![1, 3] : Fin 2 → ℝ≥0) i)
    ![2, 2]) Set.univ 1 := by
  rw [isMaxOn_binLikelihood_iff _ _ (by simp [Fin.sum_univ_two]) (by
    intro i hi; fin_cases i <;> simp_all), sqrt_example]

example : ¬ IsMaxOn (fun t : ℝ≥0 => binLikelihood (fun i => t ^ 2 * (![1, 3] : Fin 2 → ℝ≥0) i)
    ![2, 2]) Set.univ 2 := by
  rw [isMaxOn_binLikelihood_iff _ _ (by simp [Fin.sum_univ_two]) (by
    intro i hi; fin_cases i <;> simp_all), sqrt_example]
  norm_num

-- Without `D i = 0` whenever `M i = 0`: an observed entry of mean `0` makes the likelihood `0` at
-- every rate, so the rate `0` maximizes it, though `θ̂ = 1`.
example : IsMaxOn (fun t : ℝ≥0 => binLikelihood (fun i => t ^ 2 * (![0, 1] : Fin 2 → ℝ≥0) i)
    ![1, 0]) Set.univ 0 := by
  rw [isMaxOn_univ_iff]
  intro t
  simp [binLikelihood_eq, Fin.prod_univ_two]

-- Without `∑ M i > 0`: for the model spectrum `0` and no observation the likelihood is `1` at
-- every rate, so the rate `1` maximizes it, though `θ̂ = 0`.
example : IsMaxOn (fun t : ℝ≥0 => binLikelihood (fun i => t ^ 2 * (0 : Fin 1 → ℝ≥0) i)
    (fun _ => 0)) Set.univ 1 := by
  rw [isMaxOn_univ_iff]
  intro t
  simp [binLikelihood_eq]

end DomainsTest.Biology.PopulationGenetics.Diffusion.TwoLocusSpectrum
