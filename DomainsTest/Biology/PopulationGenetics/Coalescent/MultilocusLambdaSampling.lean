/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambdaSampling
import Mathlib.Tactic.NormNum

/-! Concrete trials for the finite multilocus event and trunk models. -/

open Matrix MeasureTheory unitInterval
open Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambda
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent

private abbrev Alleles (_ : Fin 2) := Fin 2

private def h00 : Haplotype Alleles := fun _ => 0
private def h01 : Haplotype Alleles := ![0, 1]
private def h10 : Haplotype Alleles := ![1, 0]
private def h11 : Haplotype Alleles := ![1, 1]

private theorem h01_ne_h00 : h01 ≠ h00 := by decide

private def pairSample : Counts Alleles := copies h00 2 + copies h01 1

-- A backward mutation changes only the specified locus, and preserves the other counts.
example : predecessor pairSample (.inl (h01, ⟨0, 1⟩)) = copies h00 2 + copies h11 1 := by
  have hu : Function.update h01 0 1 = h11 := by decide
  funext g
  by_cases hg : h01 = g
  · subst g
    simp [predecessor, pairSample, hu, copies, Pi.add_apply, Pi.sub_apply]
  · simp [predecessor, pairSample, hu, copies, Pi.add_apply, Pi.sub_apply, hg]

-- A two-merger of the two present copies deletes one copy, not both.
example : predecessor pairSample (.inr (h00, 2)) = copies h00 1 + copies h01 1 := by
  funext g
  by_cases hg : h00 = g
  · subst g
    simp [predecessor, pairSample, copies, Pi.add_apply, Pi.sub_apply, h01_ne_h00]
  · simp [predecessor, pairSample, copies, Pi.add_apply, Pi.sub_apply, hg]

-- In a reproduction event the lowest selected level copies into the other selected levels.
example : lookdownCopy ({1, 2} : Finset (Fin 3)) ![h00, h01, h10] = ![h00, h01, h01] := by
  decide

-- The atom at zero is counted once, even for a mixed-type trunk.
example : trunkRate (Measure.dirac 0) pairSample = 3 / 2 := by
  rw [trunkRate_dirac_zero]
  have hn : sampleSize pairSample = 3 := by
    simp [sampleSize, pairSample, copies, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
  simp [hn]

-- Adding identical copies uses a successively enlarged, not a shrinking, sample.
example : repeatedCsd (fun n h => (n h : ℝ)) pairSample h00 2 = 6 := by
  norm_num [repeatedCsd, Finset.prod_range_succ, pairSample, copies, Pi.add_apply, h01_ne_h00]

-- Degenerate frequency mixing gives likelihood one to a single-type sample and zero to a
-- sample that also contains a type of frequency zero.
private noncomputable def pointFrequency : frequencyVectors Alleles :=
  ⟨fun h => (Convexity.StdSimplex.single (R := ℝ) h00).weights h, ⟨_, rfl⟩⟩

private noncomputable def pointLaw : ProbabilityMeasure (frequencyVectors Alleles) :=
  ⟨Measure.dirac pointFrequency, inferInstance⟩

example : orderedLikelihood pointLaw pairSample = 0 := by
  change (∫ x : frequencyVectors Alleles, ∏ h, x.val h ^ pairSample h
    ∂Measure.dirac pointFrequency) = 0
  rw [integral_dirac]
  apply Finset.prod_eq_zero (Finset.mem_univ h01)
  simp [pointFrequency, pairSample, copies, Pi.add_apply, h01_ne_h00]

-- With no mutation, the Kingman transition copies from the trunk with its empirical frequency.
private noncomputable def noMutation : MutationModel Alleles where
  rate := fun _ => 0
  transition := fun _ => 1
  stochastic := fun _ => one_mem _

example : trunkTransition (Measure.dirac 0) noMutation pairSample h10 h01 = 1 / 3 := by
  rw [trunkTransition_dirac_zero]
  have hn : sampleSize pairSample = 3 := by
    simp [sampleSize, pairSample, copies, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
  have hf : trunkFrequencies pairSample h01 = 1 / 3 := by
    unfold trunkFrequencies
    rw [hn]
    norm_num [pairSample, copies, Pi.add_apply, Ne.symm h01_ne_h00]
  norm_num [noMutation, MutationModel.totalRate, MutationModel.eventRate, hn, hf]
