/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PartitionedPangenome
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for the PPanGGOLiN multivariate Bernoulli mixture

* Presence/absence: four genes in families `(0, 0, 1, 2)` and genomes `(0, 1, 1, 0)`, so family
  `0` is present in both genomes, family `1` only in genome `1` and family `2` only in genome `0`.
* The witness `θ₀` has `K = 3` partitions over two genomes, proportions `(1/6, 1/3, 1/2)`,
  centroids `(1, 1)`, `(1, 0)`, `(0, 0)` (persistent, shell, cloud) and asymmetric dispersions
  `(1/10, 1/5)`, `(1/4, 1/3)`, `(1/5, 1/10)`. The pattern `(1, 1)` has probability `16/75` and
  posterior membership probabilities `(9/16, 25/64, 3/64)`, so it is assigned to partition `0`
  and is persistent; the pattern `(0, 1)` has probability `73/900` and posterior membership
  probabilities `(12/73, 25/73, 36/73)`, all at most `1/2`, so it goes to the shell. A matrix with
  these two rows has probability `16/75 · 73/900`, BIC `log (16/75) + log (73/900) - 6 log 2` and
  ICL strictly below it. The dispersions of `θ₀` are not shared; those of `θ₁` are.
* Triangular initialization: `s = 1/2` for `K = 3` and `K = 4`, `s = 1/3` for `K = 5`; the
  centroids are ones exactly up to partition `⌊K/2⌋` (including the boundary `k + 1 = K/2` for
  `K = 4`), and the dispersions rise and fall, for example `(1/2, 1, 1/2)` for `K = 3` and
  `(1/3, 2/3, 1, 2/3, 1/3)` for `K = 5`.
* Dimensions: `K (N + 2) = 12` and `K (2N + 1) = 15` for `K = 3`, `N = 2`.
* Direct computations from the definitions, not through the module's theorems: the law at `(1, 1)`
  and the matrix law, the assignment of `(1/10, 1/10, 4/5)` (not to the shell), the class of the
  centroid over no genomes (persistent), the BIC `2 log (16/75) + log (73/900) - 6 log 3` of a
  matrix with `F = 3` rows `(1, 1)`, `(1, 1)`, `(0, 1)` over `N = 2` genomes, and ICL below BIC
  from the six posterior membership probabilities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Real
open Cslib.MachineLearning.LatentVariable.ExpectationMaximization (marginal logLik posterior
  postEntropy)
open Domains.Biology.Omics.PartitionedPangenome

namespace DomainsTest.Biology.Omics.PartitionedPangenome

/-! ## Presence/absence -/

/-- The families of four genes. -/
def fam : Fin 4 → Fin 3 := ![0, 0, 1, 2]
/-- The genomes of four genes. -/
def genome : Fin 4 → Fin 2 := ![0, 1, 1, 0]

example : presenceAbsence fam genome 0 0 = true := by decide
example : presenceAbsence fam genome 0 1 = true := by decide
example : presenceAbsence fam genome 1 0 = false := by decide
example : presenceAbsence fam genome 1 1 = true := by decide
example : presenceAbsence fam genome 2 0 = true := by decide
example : presenceAbsence fam genome 2 1 = false := by decide

/-! ## A three-partition model -/

/-- The proportions `(1/6, 1/3, 1/2)`. -/
noncomputable def w : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]

theorem w_nonneg (k : Fin 3) : 0 ≤ w k := by
  fin_cases k <;> norm_num [w]

/-- The probability mass function with values `(1/6, 1/3, 1/2)`. -/
noncomputable def π₀ : PMF (Fin 3) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (w k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => w_nonneg k]
    norm_num [w, Fin.sum_univ_three])

theorem π₀_toReal (k : Fin 3) : (π₀ k).toReal = w k := by
  rw [π₀, PMF.ofFintype_apply, ENNReal.toReal_ofReal (w_nonneg k)]

/-- The centroids `(1, 1)`, `(1, 0)` and `(0, 0)`. -/
def c : Fin 3 → Fin 2 → Bool := ![![true, true], ![true, false], ![false, false]]

/-- The dispersions `(1/10, 1/5)`, `(1/4, 1/3)` and `(1/5, 1/10)`. -/
noncomputable def d : Fin 3 → Fin 2 → ℝ := ![![1 / 10, 1 / 5], ![1 / 4, 1 / 3], ![1 / 5, 1 / 10]]

theorem d_mem (k : Fin 3) (j : Fin 2) : d k j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases k <;> fin_cases j <;> norm_num [d]

theorem d_le_half (k : Fin 3) (j : Fin 2) : d k j ≤ 1 / 2 := by
  fin_cases k <;> fin_cases j <;> norm_num [d]

/-- The witness: three partitions over two genomes. -/
noncomputable def θ₀ : Params 3 (Fin 2) where
  three_le := le_rfl
  weight := π₀
  centroid := c
  dispersion k j := ⟨d k j, d_mem k j⟩
  dispersion_le_half k j := d_le_half k j

theorem joint_θ₀ (x : Fin 2 → Bool) (k : Fin 3) :
    joint θ₀ x k = w k * ((if x 0 = c k 0 then 1 - d k 0 else d k 0) *
      (if x 1 = c k 1 then 1 - d k 1 else d k 1)) := by
  rw [joint, centroidBernoulliWeight_eq_prod_ite, Fin.prod_univ_two]
  exact congrArg (· * _) (π₀_toReal k)

example : joint θ₀ ![true, true] 0 = 3 / 25 := by
  rw [joint_θ₀]; norm_num [w, c, d]

-- Swapping each dispersion with its complement would give `1/6 · 1/10 · 1/5 = 1/300`.
example : joint θ₀ ![true, true] 0 ≠ 1 / 300 := by
  rw [joint_θ₀]; norm_num [w, c, d]

example : joint θ₀ ![false, true] 2 = 1 / 25 := by
  rw [joint_θ₀]; norm_num [w, c, d]

theorem marginal_TT : marginal joint θ₀ ![true, true] = 16 / 75 := by
  simp only [marginal, Fin.sum_univ_three, joint_θ₀]
  norm_num [w, c, d]

theorem marginal_FT : marginal joint θ₀ ![false, true] = 73 / 900 := by
  simp only [marginal, Fin.sum_univ_three, joint_θ₀]
  norm_num [w, c, d]

example : θ₀.law.real {![true, true]} = 16 / 75 := by
  rw [law_real_singleton, marginal_TT]

-- Equal proportions would give `(18/25 + 1/4 + 1/50) / 3 = 33/100`.
example : θ₀.law.real {![true, true]} ≠ 33 / 100 := by
  rw [law_real_singleton, marginal_TT]; norm_num

theorem posterior_TT_0 : posterior joint θ₀ ![true, true] 0 = 9 / 16 := by
  rw [posterior, marginal_TT, joint_θ₀]; norm_num [w, c, d]

theorem posterior_TT_1 : posterior joint θ₀ ![true, true] 1 = 25 / 64 := by
  rw [posterior, marginal_TT, joint_θ₀]; norm_num [w, c, d]

theorem posterior_TT_2 : posterior joint θ₀ ![true, true] 2 = 3 / 64 := by
  rw [posterior, marginal_TT, joint_θ₀]; norm_num [w, c, d]

theorem posterior_FT_0 : posterior joint θ₀ ![false, true] 0 = 12 / 73 := by
  rw [posterior, marginal_FT, joint_θ₀]; norm_num [w, c, d]

theorem posterior_FT_1 : posterior joint θ₀ ![false, true] 1 = 25 / 73 := by
  rw [posterior, marginal_FT, joint_θ₀]; norm_num [w, c, d]

theorem posterior_FT_2 : posterior joint θ₀ ![false, true] 2 = 36 / 73 := by
  rw [posterior, marginal_FT, joint_θ₀]; norm_num [w, c, d]

-- The posterior is the conditional probability of the partition under the joint law.
example : (centroidBernoulliMixtureJoint θ₀.weight θ₀.centroid θ₀.dispersion).real
      ({0} ×ˢ {![true, true]}) /
    (centroidBernoulliMixtureJoint θ₀.weight θ₀.centroid θ₀.dispersion).real
      (Set.univ ×ˢ {![true, true]}) = 9 / 16 := by
  rw [← posterior_eq_div, posterior_TT_0]

/-! ## Assignment of families -/

theorem marginal_TT_ne : marginal joint θ₀ ![true, true] ≠ 0 := by
  rw [marginal_TT]; norm_num

theorem assign_TT : assign (posterior joint θ₀ ![true, true]) = some 0 := by
  rw [assign_eq_some_iff (posterior_nonneg θ₀ _) (sum_posterior θ₀ _ marginal_TT_ne),
    posterior_TT_0]
  norm_num

example : assign (posterior joint θ₀ ![true, true]) ≠ some 1 := by
  rw [Ne, assign_eq_some_iff (posterior_nonneg θ₀ _) (sum_posterior θ₀ _ marginal_TT_ne),
    posterior_TT_1]
  norm_num

theorem assign_FT : assign (posterior joint θ₀ ![false, true]) = none := by
  rw [assign_eq_none_iff]
  intro k
  fin_cases k
  · simp only [Fin.zero_eta, posterior_FT_0]; norm_num
  · simp only [Fin.mk_one, posterior_FT_1]; norm_num
  · simp only [Fin.reduceFinMk, posterior_FT_2]; norm_num

example : assign (![1 / 10, 1 / 10, 4 / 5] : Fin 3 → ℝ) = some 2 := by
  rw [assign_eq_some_iff (fun k => by fin_cases k <;> norm_num) (by
    norm_num [Fin.sum_univ_three])]
  norm_num

example : assign (![2 / 5, 1 / 5, 2 / 5] : Fin 3 → ℝ) = none := by
  rw [assign_eq_none_iff]
  intro k
  fin_cases k <;> norm_num

example : partitionClass (![true, true] : Fin 2 → Bool) = .persistent := by decide
example : partitionClass (![true, false] : Fin 2 → Bool) = .shell := by decide
example : partitionClass (![false, false] : Fin 2 → Bool) = .cloud := by decide
example : partitionClass (![false, true] : Fin 2 → Bool) ≠ .persistent := by decide
example : partitionClass (![false, false] : Fin 2 → Bool) ≠ .shell := by decide

example : familyClass θ₀.centroid (posterior joint θ₀ ![true, true]) = .persistent := by
  rw [familyClass, assign_TT]
  change partitionClass (c 0) = .persistent
  decide

example : familyClass θ₀.centroid (posterior joint θ₀ ![false, true]) = .shell := by
  rw [familyClass, assign_FT]
  rfl

example : familyClass θ₀.centroid (![1 / 10, 1 / 10, 4 / 5] : Fin 3 → ℝ) = .cloud := by
  have h : assign (![1 / 10, 1 / 10, 4 / 5] : Fin 3 → ℝ) = some 2 := by
    rw [assign_eq_some_iff (fun k => by fin_cases k <;> norm_num) (by
      norm_num [Fin.sum_univ_three])]
    norm_num
  rw [familyClass, h]
  change partitionClass (c 2) = .cloud
  decide

example : familyClass θ₀.centroid (![1 / 10, 4 / 5, 1 / 10] : Fin 3 → ℝ) = .shell := by
  have h : assign (![1 / 10, 4 / 5, 1 / 10] : Fin 3 → ℝ) = some 1 := by
    rw [assign_eq_some_iff (fun k => by fin_cases k <;> norm_num) (by
      norm_num [Fin.sum_univ_three])]
    norm_num
  rw [familyClass, h]
  change partitionClass (c 1) = .shell
  decide

example : familyClass θ₀.centroid (![1 / 10, 1 / 10, 4 / 5] : Fin 3 → ℝ) ≠ .persistent := by
  have h : assign (![1 / 10, 1 / 10, 4 / 5] : Fin 3 → ℝ) = some 2 := by
    rw [assign_eq_some_iff (fun k => by fin_cases k <;> norm_num) (by
      norm_num [Fin.sum_univ_three])]
    norm_num
  rw [familyClass, h]
  change partitionClass (c 2) ≠ .persistent
  decide

/-! ## Shared dispersions -/

example : ¬ θ₀.SharedDispersion := by
  intro h
  have h1 := congrArg Subtype.val (h 0 0 1)
  change d 0 0 = d 0 1 at h1
  norm_num [d] at h1

/-- The dispersions `1/10`, `1/4` and `1/5`, shared across genomes. -/
noncomputable def dShared : Fin 3 → ℝ := ![1 / 10, 1 / 4, 1 / 5]

theorem dShared_mem (k : Fin 3) : dShared k ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases k <;> norm_num [dShared]

/-- A model with shared dispersions. -/
noncomputable def θ₁ : Params 3 (Fin 2) where
  three_le := le_rfl
  weight := π₀
  centroid := c
  dispersion k _ := ⟨dShared k, dShared_mem k⟩
  dispersion_le_half k _ := by fin_cases k <;> norm_num [dShared]

example : θ₁.SharedDispersion := fun _ _ _ => rfl

/-! ## The matrix law and the criteria -/

/-- The matrix with rows `(1, 1)` and `(0, 1)`. -/
def X₀ : Fin 2 → Fin 2 → Bool := ![![true, true], ![false, true]]

example : (θ₀.matrixLaw 2).real {X₀} = 16 / 75 * (73 / 900) := by
  rw [matrixLaw_real_singleton, Fin.prod_univ_two]
  exact congrArg₂ (· * ·) marginal_TT marginal_FT

theorem logLik_X₀ : logLik joint X₀ θ₀ = log (16 / 75) + log (73 / 900) := by
  simp only [logLik, Fin.sum_univ_two]
  rw [show X₀ 0 = ![true, true] from rfl, show X₀ 1 = ![false, true] from rfl, marginal_TT,
    marginal_FT]

example : logLik joint X₀ θ₀ = log (16 / 75 * (73 / 900)) := by
  rw [logLik_eq_log_matrixLaw θ₀ X₀ fun i => by
      fin_cases i
      · exact marginal_TT_ne
      · change marginal joint θ₀ ![false, true] ≠ 0
        rw [marginal_FT]; norm_num,
    matrixLaw_real_singleton, Fin.prod_univ_two]
  exact congrArg log (congrArg₂ (· * ·) marginal_TT marginal_FT)

example : paramDim 3 2 = 12 := rfl
example : freeParamDim 3 2 = 15 := rfl
example : paramDim 3 2 ≠ freeParamDim 3 2 := by decide

theorem bicCriterion_X₀ : bicCriterion θ₀ X₀ = log (16 / 75) + log (73 / 900) - 6 * log 2 := by
  rw [bicCriterion, bic, logLik_X₀, Fintype.card_fin]
  norm_num [paramDim]

theorem postEntropy_X₀ : postEntropy joint X₀ θ₀ =
    -((9 / 16 * log (9 / 16) + 25 / 64 * log (25 / 64) + 3 / 64 * log (3 / 64)) +
      (12 / 73 * log (12 / 73) + 25 / 73 * log (25 / 73) + 36 / 73 * log (36 / 73))) := by
  simp only [postEntropy, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [show X₀ 0 = ![true, true] from rfl, show X₀ 1 = ![false, true] from rfl, posterior_TT_0,
    posterior_TT_1, posterior_TT_2, posterior_FT_0, posterior_FT_1, posterior_FT_2]

example : iclCriterion θ₀ X₀ = log (16 / 75) + log (73 / 900) - 6 * log 2 +
    ((9 / 16 * log (9 / 16) + 25 / 64 * log (25 / 64) + 3 / 64 * log (3 / 64)) +
      (12 / 73 * log (12 / 73) + 25 / 73 * log (25 / 73) + 36 / 73 * log (36 / 73))) := by
  rw [iclCriterion_eq_bicCriterion_sub_postEntropy, bicCriterion_X₀, postEntropy_X₀]
  ring

example : iclCriterion θ₀ X₀ < bicCriterion θ₀ X₀ := by
  rw [iclCriterion_eq_bicCriterion_sub_postEntropy, postEntropy_X₀]
  have neg : ∀ t : ℝ, 0 < t → t < 1 → t * log t < 0 := fun t h0 h1 =>
    mul_neg_of_pos_of_neg h0 (log_neg h0 h1)
  have := neg (9 / 16) (by norm_num) (by norm_num)
  have := neg (25 / 64) (by norm_num) (by norm_num)
  have := neg (3 / 64) (by norm_num) (by norm_num)
  have := neg (12 / 73) (by norm_num) (by norm_num)
  have := neg (25 / 73) (by norm_num) (by norm_num)
  have := neg (36 / 73) (by norm_num) (by norm_num)
  linarith

/-! ## The triangular initialization -/

theorem ceil_three : ⌈((3 : ℕ) : ℝ) / 2⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

theorem ceil_four : ⌈((4 : ℕ) : ℝ) / 2⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

theorem ceil_five : ⌈((5 : ℕ) : ℝ) / 2⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

example : initStep 3 = 1 / 2 := by rw [initStep, ceil_three]; norm_num
example : initStep 5 = 1 / 3 := by rw [initStep, ceil_five]; norm_num
example : initStep 5 ≠ 2 / 5 := by rw [initStep, ceil_five]; norm_num

example (k : Fin 3) : initWeight 3 k = 1 / 3 := by norm_num [initWeight]
example (k : Fin 4) : initWeight 4 k ≠ 1 / 3 := by norm_num [initWeight]

example : initCentroid 3 0 = true := by norm_num [initCentroid]
example : initCentroid 3 1 = false := by norm_num [initCentroid]
example : initCentroid 3 2 = false := by norm_num [initCentroid]
example : initCentroid 4 1 = true := by norm_num [initCentroid]
example : initCentroid 4 2 = false := by norm_num [initCentroid]
example : initCentroid 5 1 = true := by norm_num [initCentroid]
example : initCentroid 5 2 = false := by norm_num [initCentroid]

example : initDispersion 3 0 = 1 / 2 := by rw [initDispersion, initStep, ceil_three]; norm_num
example : initDispersion 3 1 = 1 := by rw [initDispersion, initStep, ceil_three]; norm_num
example : initDispersion 3 2 = 1 / 2 := by rw [initDispersion, initStep, ceil_three]; norm_num
example : initDispersion 4 1 = 1 := by rw [initDispersion, initStep, ceil_four]; norm_num
example : initDispersion 4 2 = 1 := by rw [initDispersion, initStep, ceil_four]; norm_num
example : initDispersion 4 3 = 1 / 2 := by rw [initDispersion, initStep, ceil_four]; norm_num
example : initDispersion 5 0 = 1 / 3 := by rw [initDispersion, initStep, ceil_five]; norm_num
example : initDispersion 5 1 = 2 / 3 := by rw [initDispersion, initStep, ceil_five]; norm_num
example : initDispersion 5 2 = 1 := by rw [initDispersion, initStep, ceil_five]; norm_num
example : initDispersion 5 3 = 2 / 3 := by rw [initDispersion, initStep, ceil_five]; norm_num
example : initDispersion 5 4 = 1 / 3 := by rw [initDispersion, initStep, ceil_five]; norm_num
example : initDispersion 5 3 ≠ 1 / 3 := by rw [initDispersion, initStep, ceil_five]; norm_num

example : partitionClass (fun _ : Fin 2 => initCentroid 3 0) = .persistent :=
  partitionClass_initCentroid_zero (by norm_num)

example : partitionClass (fun _ : Fin 2 => initCentroid 3 2) = .cloud :=
  partitionClass_initCentroid_last (by norm_num)

/-! ## Direct computations from the definitions -/

theorem θ₀_weight_toReal (k : Fin 3) : (θ₀.weight k).toReal = w k :=
  π₀_toReal k

theorem weight_θ₀ (x : Fin 2 → Bool) (k : Fin 3) :
    centroidBernoulliWeight (θ₀.centroid k) (fun j => (θ₀.dispersion k j : ℝ)) x =
      (if x 0 = c k 0 then 1 - d k 0 else d k 0) * (if x 1 = c k 1 then 1 - d k 1 else d k 1) := by
  rw [centroidBernoulliWeight_eq_prod_ite, Fin.prod_univ_two]
  rfl

example : θ₀.law.real {![true, true]} = 16 / 75 := by
  rw [Params.law, centroidBernoulliMixture_real_singleton, Fin.sum_univ_three]
  simp only [θ₀_weight_toReal, weight_θ₀]
  norm_num [w, c, d]

example : (θ₀.matrixLaw 2).real {X₀} = 16 / 75 * (73 / 900) := by
  rw [Params.matrixLaw, centroidBernoulliMixtureSample_real_singleton, Fin.prod_univ_two,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [θ₀_weight_toReal, weight_θ₀]
  norm_num [w, c, d, X₀]

example : assign (![1 / 10, 1 / 10, 4 / 5] : Fin 3 → ℝ) ≠ none := by
  unfold assign
  split_ifs with h
  · simp
  · exact (h ⟨2, by norm_num⟩).elim

example : partitionClass (fun _ : Fin 0 => true) = .persistent := by decide

/-- The matrix with rows `(1, 1)`, `(1, 1)` and `(0, 1)`: three families over two genomes. -/
def X₁ : Fin 3 → Fin 2 → Bool := ![![true, true], ![true, true], ![false, true]]

example : bicCriterion θ₀ X₁ = 2 * log (16 / 75) + log (73 / 900) - 6 * log 3 := by
  rw [bicCriterion, bic, Fintype.card_fin]
  simp only [logLik, Fin.sum_univ_three]
  rw [show X₁ 0 = ![true, true] from rfl, show X₁ 1 = ![true, true] from rfl,
    show X₁ 2 = ![false, true] from rfl, marginal_TT, marginal_FT]
  norm_num [paramDim]
  ring

example : iclCriterion θ₀ X₀ < bicCriterion θ₀ X₀ := by
  rw [iclCriterion, icl, bicCriterion]
  have pos : ∀ t : ℝ, 0 < t → t < 1 → 0 < negMulLog t := fun t h0 h1 => by
    simp only [negMulLog]
    exact mul_pos_of_neg_of_neg (by linarith) (log_neg h0 h1)
  have hE : 0 < classificationEntropy fun i k => posterior joint θ₀ (X₀ i) k := by
    simp only [classificationEntropy, Fin.sum_univ_two, Fin.sum_univ_three]
    rw [show X₀ 0 = ![true, true] from rfl, show X₀ 1 = ![false, true] from rfl, posterior_TT_0,
      posterior_TT_1, posterior_TT_2, posterior_FT_0, posterior_FT_1, posterior_FT_2]
    have := pos (9 / 16) (by norm_num) (by norm_num)
    have := pos (25 / 64) (by norm_num) (by norm_num)
    have := pos (3 / 64) (by norm_num) (by norm_num)
    have := pos (12 / 73) (by norm_num) (by norm_num)
    have := pos (25 / 73) (by norm_num) (by norm_num)
    have := pos (36 / 73) (by norm_num) (by norm_num)
    linarith
  linarith

end DomainsTest.Biology.Omics.PartitionedPangenome
