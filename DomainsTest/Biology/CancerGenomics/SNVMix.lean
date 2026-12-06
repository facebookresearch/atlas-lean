/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.SNVMix
import Mathlib.Tactic.NormNum

/-! # Checks for the SNVMix1 count model and the assignment conventions -/

public noncomputable section

namespace Domains.Biology.CancerGenomics.SNVMix.Tests

open Domains.Biology.CancerGenomics.SNVMix Convexity Finset
open MathlibExt.Probability.Statistics.Bayesian
open scoped unitInterval

private def symmetricPrior : Prior :=
  ⟨fun _ => 2, fun _ => 2, fun _ => 2, fun _ => by norm_num,
    fun _ => by norm_num, fun _ => by norm_num⟩

private def observations : Fin 2 → Site := ![⟨2, 2⟩, ⟨8, 3⟩]
private def assignTwo : Fin 2 → Fin 3 := ![0, 1]

-- The two joint counts at the first class are 2 successes in 2 reads. An unassigned
-- observation contributes nothing to the Beta mode, but one to each printed sum.
example : printedMuTerms symmetricPrior observations assignTwo 0 = (4, 5) := by
  have h0 : ((observations 0).refCount : ℕ) = 2 := rfl
  have d0 : (observations 0).depth = 2 := rfl
  norm_num [printedMuTerms, symmetricPrior, assignTwo, Fin.sum_univ_two, h0, d0]

private theorem twoRegular (r : Fin 2 → StdSimplex ℝ (Fin 3)) :
    (powers symmetricPrior observations r).Regular :=
  powers_regular_of_one_le _ _ _ (fun _ => by norm_num [symmetricPrior])
    (fun _ => by norm_num [symmetricPrior]) (fun _ => by norm_num [symmetricPrior])

example : (((powers symmetricPrior observations (indicators assignTwo)).mode
    (twoRegular _)).mu 0 : ℝ) = 3 / 4 := by
  have h0 : ((observations 0).refCount : ℕ) = 2 := rfl
  have d0 : (observations 0).depth = 2 := rfl
  rw [mode_mu_eq]
  all_goals norm_num [counts, indicators, StdSimplex.single, symmetricPrior, h0, d0,
    assignTwo, Fin.sum_univ_two]

-- Two sites assigned to the first of three classes. Dirichlet(2,2,2) gives a posterior
-- mean of 1/2 there, while the mode has weight 3/5.
example : (paperMix symmetricPrior (fun _ : Fin 2 => 0)).weights 0 = 1 / 2 := by
  rw [paperMix_weights]
  norm_num [symmetricPrior, Fin.sum_univ_three]

example : (((powers symmetricPrior observations (indicators fun _ => 0)).mode
    (twoRegular _)).mix.weights 0) = 3 / 5 := by
  norm_num [Powers.mode, StdSimplex.normalizeWeights, powers, counts_indicators_sites,
    symmetricPrior, Fin.sum_univ_three]

-- Zero depth conveys no information: every posterior class weight is its prior weight.
private def emptySite : Site := ⟨0, 0⟩

private theorem emptyEvidence (θ : Parameters) : evidence θ emptySite = 1 := by
  simp [evidence, finiteEvidence, component_eq, emptySite]

example (θ : Parameters) (k : Fin 3) :
    (posterior θ emptySite (by rw [emptyEvidence]; norm_num)).weights k = θ.mix.weights k := by
  rw [posterior_weights, emptyEvidence]
  simp [component_eq, emptySite]

-- A class with success probability zero cannot explain a positive reference count.
private def impossibleModel : Parameters := ⟨.single 0, fun _ => 0⟩

example : evidence impossibleModel ⟨1, 1⟩ = 0 := by
  simp [evidence, finiteEvidence, component_eq, impossibleModel]

example (θ : Parameters) : likelihood θ (Fin.elim0 : Fin 0 → Site) = 1 := by simp [likelihood]

-- Empty training with all three flat Beta(1,1) priors is precisely a 0/0 in (4),
-- not a fitted zero. The regular MAP objective has a whole interval of modes there.
private def flatPrior : Prior :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => by norm_num,
    fun _ => by norm_num, fun _ => by norm_num⟩

example : printedUpdate flatPrior (Fin.elim0 : Fin 0 → Site) Fin.elim0 = none := by
  norm_num [printedUpdate, printedMuTerms, flatPrior]

theorem defaultNonrefMean : ((initial defaultPrior).mu 2 : ℝ) = 1 / 1001 := by
  norm_num [initial, defaultPrior]

-- These positive scores exhibit a strict decrease if (3) is used as a Dirichlet MAP step.
private def normalized (a : Fin 3 → ℝ) (h : ∀ k, 0 ≤ a k) (s : ∑ k, a k = 1) : Parameters :=
  ⟨.ofWeights a h s, fun _ => ⟨1 / 2, by constructor <;> norm_num⟩⟩

private def atMode := normalized ![3/5, 1/5, 1/5] (by intro k; fin_cases k <;> norm_num)
  (by norm_num [Fin.sum_univ_three])

private def atMean := normalized ![1/2, 1/4, 1/4] (by intro k; fin_cases k <;> norm_num)
  (by norm_num [Fin.sum_univ_three])

example : completeScore symmetricPrior (fun _ : Fin 2 => emptySite) (fun _ => 0) atMean <
    completeScore symmetricPrior (fun _ : Fin 2 => emptySite) (fun _ => 0) atMode := by
  norm_num [completeScore, completeLikelihood, symmetricPrior, atMean, atMode, normalized,
    component_eq, emptySite, Fin.prod_univ_two, Fin.prod_univ_three]

-- For depths 1 and 2, with a uniform class prior and mu = (1,1/2,0),
-- the observation of one reference read out of two can only come from class 1.
private def separated : Parameters :=
  ⟨(initial symmetricPrior).mix, ![1, ⟨1/2, by constructor <;> norm_num⟩, 0]⟩

private def oneOfTwo : Site := ⟨2, 1⟩

private theorem oneOfTwoEvidence : evidence separated oneOfTwo = 1 / 6 := by
  norm_num [evidence, finiteEvidence, component_eq, oneOfTwo, separated, initial,
    symmetricPrior, StdSimplex.normalizeWeights, Fin.sum_univ_three, Nat.choose]

example : variantProbability separated oneOfTwo (by rw [oneOfTwoEvidence]; norm_num) = 1 := by
  rw [variantProbability_eq, posterior_weights, oneOfTwoEvidence]
  norm_num [component_eq, oneOfTwo, separated]

-- A posterior, not a hard assignment: one reference read out of one leaves both
-- classes 0 and 1 possible. Their weights are 2/3 and 1/3 respectively.
private def singleRead : Site := ⟨1, 1⟩

private theorem singleEvidence : evidence separated singleRead = 1 / 2 := by
  norm_num [evidence, finiteEvidence, component_eq, singleRead, separated, initial,
    symmetricPrior, StdSimplex.normalizeWeights, Fin.sum_univ_three, Nat.choose]

example : (posterior separated singleRead (by rw [singleEvidence]; norm_num)).weights 1 =
    1 / 3 := by
  rw [posterior_weights, singleEvidence]
  norm_num [component_eq, singleRead, separated, initial, symmetricPrior,
    StdSimplex.normalizeWeights, Fin.sum_univ_three]

private def noRefRead : Site := ⟨1, 0⟩

-- One reference and one non-reference count, each at depth one. Independent labels give
-- (1/2)(1/2); a shared label forces both observations into class 1 and gives (1/3)(1/2)².
example : likelihood separated ![singleRead, noRefRead] = 1 / 4 ∧
    (∑ k, separated.mix.weights k * component separated singleRead k *
      component separated noRefRead k) = 1 / 12 := by
  constructor
  · rw [likelihood, Fin.prod_univ_two]
    change evidence separated singleRead * evidence separated noRefRead = _
    rw [singleEvidence]
    norm_num [evidence, finiteEvidence, component_eq, noRefRead, separated, initial,
      symmetricPrior, StdSimplex.normalizeWeights, Fin.sum_univ_three]
  · norm_num [component_eq, singleRead, noRefRead, separated, initial, symmetricPrior,
      StdSimplex.normalizeWeights, Fin.sum_univ_three]

-- The site has positive evidence, but its only supported class is 1. An unrestricted
-- assignment to 0 would still produce valid M-step numbers, so rejection must happen earlier.
private theorem possibleMixed : 0 < evidence separated oneOfTwo := by
  rw [oneOfTwoEvidence]
  norm_num

private theorem mixedPosteriorZero (h : 0 < evidence separated oneOfTwo) :
    (posterior separated oneOfTwo h).weights 0 = 0 := by
  rw [posterior_weights]
  norm_num [component_eq, oneOfTwo, separated]

private theorem mixedPosteriorOne (h : 0 < evidence separated oneOfTwo) :
    (posterior separated oneOfTwo h).weights 1 = 1 := by
  rw [posterior_weights, oneOfTwoEvidence]
  norm_num [component_eq, oneOfTwo, separated, initial, symmetricPrior,
    StdSimplex.normalizeWeights, Fin.sum_univ_three, Nat.choose]

example : (printedUpdate symmetricPrior (fun _ : Fin 1 => oneOfTwo) (fun _ => 0)).isSome = true ∧
    paperStep symmetricPrior (fun _ : Fin 1 => oneOfTwo) separated (fun _ _ => 0) = none := by
  constructor
  · have hr : (oneOfTwo.refCount : ℕ) = 1 := rfl
    have hd : oneOfTwo.depth = 2 := rfl
    norm_num [printedUpdate, printedMuTerms, symmetricPrior, hr, hd, Fin.forall_fin_succ,
      Fin.sum_univ_one]
  · simp [paperStep, possibleMixed, mixedPosteriorZero, -posterior_weights]

-- The supported assignment on the same site does give a next state.
example : (paperStep symmetricPrior (fun _ : Fin 1 => oneOfTwo) separated
    (fun _ _ => 1)).isSome = true := by
  have hr : (oneOfTwo.refCount : ℕ) = 1 := rfl
  have hd : oneOfTwo.depth = 2 := rfl
  norm_num [paperStep, possibleMixed, -posterior_weights, mixedPosteriorOne, printedUpdate,
    printedMuTerms, symmetricPrior, hr, hd, Fin.forall_fin_succ, Fin.sum_univ_one]

end Domains.Biology.CancerGenomics.SNVMix.Tests
