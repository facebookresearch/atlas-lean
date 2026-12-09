/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.GenePresenceAbsenceMixture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Boundary examples for fitting gene presence/absence mixtures

These examples compare positional labels with centroid labels, and exercise ties both in
mode selection and in the two distinct decisions made from responsibilities.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.GenePresenceAbsenceMixture

open ProbabilityTheory
open Domains.Biology.Omics.PartitionedPangenome
open Domains.Biology.Bioinformatics.GenePresenceAbsenceMixture

example : centroidBernoulliWeight (fun _ : Fin 2 => true) (fun _ => 1 / 4) ![true, false] =
    3 / 16 := by
  norm_num [centroidBernoulliWeight_eq_prod_ite, Fin.prod_univ_two]

example : (∑ x, centroidBernoulliWeight (![true, false] : Fin 2 → Bool) ![0, 1 / 2] x) = 1 :=
  sum_component _ _

example : centroidBernoulliWeight (fun _ : Fin 1 => true) (fun _ => 1 / 2) (fun _ => false) =
    centroidBernoulliWeight (fun _ : Fin 1 => true) (fun _ => 1 / 2) (fun _ => true) := by
  norm_num [centroidBernoulliWeight_eq_prod_ite]

example : centroidBernoulliWeight (fun _ : Fin 1 => true) (fun _ => 0) (fun _ => false) <
    centroidBernoulliWeight (fun _ : Fin 1 => true) (fun _ => 0) (fun _ => true) := by
  apply centroidBernoulliWeight_lt_centroid (fun _ => le_rfl) (fun _ => by norm_num)
  intro h
  exact Bool.noConfusion (congrFun h 0)

example : (∑ x : Fin 1 → Bool, ∑ k : Fin 3, (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ) k *
    centroidBernoulliWeight (fun _ => k == 0) (fun _ => 1 / 4) x) = 1 := by
  apply sum_mixture
  norm_num [Fin.sum_univ_succ]

example : initDispersion 3 0 = 1 / 2 ∧ initDispersion 3 1 = 1 ∧
    initDispersion 3 2 = 1 / 2 := by
  norm_num [initDispersion_eq_height]

example : initDispersion 4 1 = 1 ∧ initDispersion 4 2 = 1 ∧
    initDispersion 4 0 = 1 / 2 ∧ initDispersion 4 3 = 1 / 2 := by
  norm_num [initDispersion_eq_height]

example : positionClass (1 : Fin 4) = .shell ∧ positionClass (2 : Fin 4) = .shell ∧
    partitionClass (fun _ : Fin 1 => initCentroid 4 1) = .persistent ∧
    partitionClass (fun _ : Fin 1 => initCentroid 4 2) = .cloud := by
  norm_num [positionClass, partitionClass, initCentroid]

example : assignedPositionClass (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) = .shell := by
  apply assignedPositionClass_of_no_majority
  intro k
  fin_cases k <;> norm_num

example : assignedPositionClass (![1 / 6, 1 / 6, 2 / 3] : Fin 3 → ℝ) = .cloud := by
  calc assignedPositionClass _ = positionClass (2 : Fin 3) := by
         apply assignedPositionClass_of_majority
         · intro k; fin_cases k <;> norm_num
         · norm_num [Fin.sum_univ_succ]
         · norm_num
       _ = .cloud := by decide

example : updatedCentroid (![3 / 4, 1 / 4] : Fin 2 → ℝ) ![false, true] = false ∧
    updatedDispersion (![3 / 4, 1 / 4] : Fin 2 → ℝ) ![false, true] = 1 / 4 := by
  norm_num [updatedCentroid, updatedDispersion, mismatch, Fin.sum_univ_two]

example : updatedCentroid (fun _ : Fin 2 => (1 : ℝ)) ![false, true] = true ∧
    updatedDispersion (fun _ : Fin 2 => (1 : ℝ)) ![false, true] = 1 / 2 := by
  norm_num [updatedCentroid, updatedDispersion, mismatch, Fin.sum_univ_two]

example : updatedWeight (fun i : Fin 2 => if i = 0 then (![1, 0, 0] : Fin 3 → ℝ)
    else ![1 / 2, 1 / 3, 1 / 6]) 0 = 3 / 4 := by
  norm_num [updatedWeight, Fin.sum_univ_two]

example : updatedSharedDispersion (fun _ : Fin 2 => (1 : ℝ))
    (![![true, false], ![true, true]] : Fin 2 → Fin 2 → Bool) = 1 / 4 := by
  norm_num [updatedSharedDispersion, updatedCentroid, mismatch, Fin.sum_univ_two]

example : centroidBernoulliWeight (![true, false] : Fin 2 → Bool) ![0, 1 / 2] ![true, true] =
    centroidBernoulliWeight (![true, false] : Fin 2 → Bool) ![0, 1 / 2] ![true, false] := by
  apply (component_eq_mode_iff _ _ (by intro j; fin_cases j <;> norm_num [Set.mem_Icc])).2
  intro j; fin_cases j <;> simp

example (x : Fin 1 → Bool) : centroidBernoulliWeight (fun _ => false) (fun _ => 1 / 2) x =
    centroidBernoulliWeight (fun _ => true) (fun _ => 1 / 2) x := by
  simp only [centroidBernoulliWeight_eq_prod_ite]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases x j <;> norm_num

example : (1 / 2 : ℝ) ∉ Set.range (initDispersion 5) := by
  rw [mem_range_initDispersion_iff]
  rintro ⟨m, hm, hm', h⟩
  norm_num at hm' h
  interval_cases m <;> norm_num at h

private noncomputable def pointFit : Params 3 (Fin 1) where
  three_le := le_rfl
  weight := PMF.pure 0
  centroid _ _ := true
  dispersion _ _ := 0
  dispersion_le_half _ _ := by norm_num

open Cslib.MachineLearning.LatentVariable.ExpectationMaximization (posterior marginal postEntropy)

private theorem point_posterior (k : Fin 3) :
    posterior joint pointFit (fun _ => true) k = if k = 0 then 1 else 0 := by
  fin_cases k <;>
    norm_num [posterior, marginal, joint, pointFit, centroidBernoulliWeight_eq_prod_ite,
      PMF.pure_apply, Fin.sum_univ_three]

example : updatedWeight (fun _ : Fin 2 => posterior joint pointFit (fun _ => true)) 0 = 1 ∧
    updatedWeight (fun _ : Fin 2 => posterior joint pointFit (fun _ => true)) 1 = 0 := by
  norm_num [updatedWeight, point_posterior, Fin.sum_univ_two]

example : iclCriterion pointFit (fun _ : Fin 2 => fun _ => true) =
    bicCriterion pointFit (fun _ : Fin 2 => fun _ => true) := by
  rw [iclCriterion_eq_bicCriterion_sub_postEntropy]
  norm_num [postEntropy, point_posterior, Fin.sum_univ_three, Fin.sum_univ_two]

open Cslib.MachineLearning.LatentVariable.BernoulliMixture (ValidParams resp mStep mass_pos)

-- Two families and no genomes: the weight projection needs no coordinate witness.
example (θ : ValidParams 0 3) (X : Fin 2 → Fin 0 → Bool) :
    updatedWeight (fun i => resp θ (X i)) 1 = (mStep X θ).weight 1 :=
  (agrees_with_bernoulli_mStep θ X 1 (mass_pos (xs := X) ⟨by decide, fun j => j.elim0⟩ θ 1)).1

end DomainsTest.Biology.Bioinformatics.GenePresenceAbsenceMixture
