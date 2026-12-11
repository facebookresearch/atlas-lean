/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.OnlinePhylogeneticSMC
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for weights, resampling and effective sample size -/

@[expose] public section

open Domains.Biology.Phylogenetics.OnlineSMC

-- Scaling the two weights does not change the resampling probabilities.
example : (resamplingSimplex (![2, 6] : Fin 2 → ℝ)
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])).weights 1 = 3 / 4 := by
  norm_num [resamplingSimplex, Fin.sum_univ_two]

-- Both ESS endpoints are attained; zero-weight particle slots are retained.
example : effectiveSampleSize (![0, 7] : Fin 2 → ℝ) = 1 ∧
    effectiveSampleSize (![7, 7] : Fin 2 → ℝ) = 2 := by
  norm_num [effectiveSampleSize, Fin.sum_univ_two]

-- Unequal weights: mean 2, population variance 1, ESS 8/5, inverse fraction 5/4.
example : effectiveSampleSize (![1, 3] : Fin 2 → ℝ) = 8 / 5 ∧
    2 / effectiveSampleSize (![1, 3] : Fin 2 → ℝ) = 1 + 1 / 2 ^ 2 := by
  norm_num [effectiveSampleSize, Fin.sum_univ_two]

-- Outside the hypotheses of the ESS bounds, totalized division is not a particle count.
example : effectiveSampleSize (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 ∧
    effectiveSampleSize (![-1, 2] : Fin 2 → ℝ) < 1 := by
  norm_num [effectiveSampleSize, Fin.sum_univ_two]

-- Two of three child trees have the same parent, but different proposal probabilities.
private def prune : Fin 3 → Fin 2 := ![0, 0, 1]
private noncomputable def proposal : Fin 2 → Fin 3 → ℝ := ![![1 / 4, 3 / 4, 0], ![0, 0, 1]]

example : attachmentWeight prune ![2, 3] ![2, 4, 6] proposal 0 = 4 ∧
    attachmentWeight prune ![2, 3] ![2, 4, 6] proposal 1 = 8 / 3 ∧
    attachmentWeight prune ![2, 3] ![2, 4, 6] proposal 2 = 2 := by
  norm_num [attachmentWeight, prune, proposal]

-- The conditional law has two independent draws; multinomial selection uses 1/4 and 3/4,
-- not half for each position, even when both Markov kernels are identities.
open MeasureTheory ProbabilityTheory in
example : offspringLaw 2 (![1, 3] : Fin 2 → ℝ) Kernel.id Kernel.id (![0, 1] : Fin 2 → Fin 2) =
    Measure.pi (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 4) • Measure.dirac (0 : Fin 2) +
      ENNReal.ofReal (3 / 4) • Measure.dirac (1 : Fin 2)) := by
  norm_num [offspringLaw, Fin.sum_univ_two, Kernel.id_apply]

-- Even a constant readout on a cloud with nontrivial law must not turn the cloud into a point mass.
open MeasureTheory in
example (L : Measure (Fin 2 → Bool)) [hL : IsProbabilityMeasure L] :
    volume.map (coupledCloud L hL (fun _ ↦ (0 : ℝ))) = L :=
  map_coupledCloud L hL _ measurable_const

-- The sampled path law need not be the stationary path law; a dominated start needs no burn-in.
open MeasureTheory Filter in
example {T : Type*} [MeasurableSpace T] (B S : Measure (ℕ → T))
    [IsProbabilityMeasure B] [IsProbabilityMeasure S] (h : B ≪ S)
    (he : Ergodic (fun x j ↦ x (j + 1)) S) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    IsSamplerStart (S.map (fun x ↦ x 0)) k (fun m ↦ B.map (fun x (i : Fin (k m)) ↦ x i.val)) := by
  refine Or.inr ⟨B, S, 0, inferInstance, inferInstance, he, rfl, ?_, hk, fun _ ↦ rfl⟩
  change B.map id ≪ S
  rwa [Measure.map_id]

-- Repeated offspring remain separate particles: the child with label 1 occurs twice.
example : particleMean (![1, 3] : Fin 2 → ℝ) ![0, 1] (![0, 1, 1] : Fin 3 → Fin 2) = 6 / 7 := by
  norm_num [particleMean, Fin.sum_univ_three]
