/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.HaplotypeHMMGenotypingHardness
import Mathlib.Tactic.NormNum

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence.HiddenMarkovLaw
open Domains.Biology.StatisticalGenetics.HaplotypeGenotyping

private noncomputable def biased : HMM Unit Bool ℝ where
  init _ := 1
  trans _ _ := 1
  emit _ b := if b then 3 / 4 else 1 / 4

private lemma valid : Normalized biased := by
  constructor
  · simp [biased]
  · simp [biased]
  · simp [biased]
  · simp [biased]
  · intro s b; cases b <;> norm_num [biased]
  · norm_num [biased, Fintype.sum_bool]

example : genotypePosterior biased 0 (encodeWord fun _ => true) = 3 / 4 := by
  rw [(posterior_fairPrefix valid 0).1]
  simp [likelihood_eq_sum_forward, forward, biased, extend]

example : genotypePosterior biased 0 (1, fun _ => 2) = 0 := by
  apply (posterior_fairPrefix valid 0).2
  rintro ⟨w, hw⟩
  have he : (if w 0 then (1 : Fin 3) else 0) = 2 :=
    congrArg (fun g : Fin 3 × (Fin 1 → Fin 3) => g.2 0) hw
  clear hw
  cases hx : w 0 <;> simp [hx] at he

-- An isolated vertex contributes only its own one-hot string. On two vertices each such
-- genotype has posterior 1/2; the threshold for a clique of size two is not reached.
open Cslib.MachineLearning.Sequence.CliqueWord in
example : genotypePosterior (cliqueHMM (⊥ : SimpleGraph (Fin 2))) 1
    (encodeWord fun i => decide (i = 0)) = 1 / 2 := by
  rw [(posterior_fairPrefix (normalized_cliqueHMM _) 1).1, likelihood_cliqueHMM]
  have hc : (compatible (⊥ : SimpleGraph (Fin 2)) (fun i => decide (i = 0))).card = 1 := by decide
  have hz : normalizer (⊥ : SimpleGraph (Fin 2)) = 2 := by decide
  norm_num [hc, hz]

-- With no read information, a deterministic zero mother and one father give a heterozygote.
private noncomputable def constantParent (b : Bool) : HMM (Fin 1) Bool ℝ where
  init _ := 1
  trans _ _ := 1
  emit _ a := if a = b then 1 else 0

example : sitePosterior (constantParent false) (constantParent true) (fun _ _ => 1) 0 0 1 = 1 := by
  norm_num [sitePosterior, likelihood_eq_sum_forward, forward, founderPairs, restrictSite,
    WantedExt.Biology.DriveResistanceTransmissionWanted.copies, constantParent]
