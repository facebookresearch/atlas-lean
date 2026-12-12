/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.HaplotypeHMMGenotypingHardness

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
  have he := congrArg (fun g : Fin 3 × (Fin 1 → Fin 3) => g.2 0) hw
  cases hx : w 0 <;> simp_all [encodeWord]
