/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MinimalClade
import Mathlib.Tactic.NormNum

/-!
# Tests for the minimal clade size of the Bolthausen–Sznitman coalescent

The jump chain stays put when no merger can happen (`Λ = 0`) and merging no block changes
nothing. Small sample sizes, compared with a direct first-jump computation from the rates
`λ_{b,k} = (k - 2)! (b - k)! / (b - 1)!`: for two individuals the minimal clade is the whole
sample; for three, the next jump merges a given pair with probability `1/4` and all three with
probability `1/4`, so `P(X_3 = 2) = P(X_3 = 3) = 1/2`; for four, the law is `5/12, 1/4, 1/3` on
`2, 3, 4`. A minimal clade is never a single individual.
-/

@[expose] public section

open Finset MeasureTheory

namespace MathlibExtTest.Biology.PopulationGenetics.Coalescent.MinimalClade

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.MinimalClade
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

/-- With `Λ = 0` no merger ever happens: the jump chain stays put. -/
example {n : ℕ} (π : SamplePartition n) : jumpKernel 0 π = PMF.pure π := by
  have h : LambdaCoalescent.totalMergerRate (0 : Measure unitInterval) #π.parts = 0 := by
    simp [LambdaCoalescent.totalMergerRate, LambdaCoalescent.mergerRate,
      unitIntervalMoment]
  simp [jumpKernel, h]

/-- Merging no block changes nothing. -/
example {n : ℕ} (π : SamplePartition n) : mergeBlocks π ∅ = π := by
  simp [mergeBlocks]

private lemma e0 : meanInvTablesAddOne 0 = 1 := by
  simpa using sum_meanInvTablesAddOne_div (n := 1) le_rfl

private lemma e1 : meanInvTablesAddOne 1 = 1 / 2 := by
  have h := sum_meanInvTablesAddOne_div (n := 2) (by norm_num)
  rw [show Icc 1 2 = {1, 2} by rfl, sum_pair (by norm_num)] at h
  norm_num [e0] at h
  linarith

private lemma e2 : meanInvTablesAddOne 2 = 5 / 12 := by
  have h := sum_meanInvTablesAddOne_div (n := 3) (by norm_num)
  rw [show Icc 1 3 = {1, 2, 3} by rfl, sum_insert (by decide), sum_pair (by norm_num)] at h
  norm_num [e0, e1] at h
  linarith

private lemma minimalCladeLaw_volume_apply {n j : ℕ} (hn : 2 ≤ n) :
    (minimalCladeLaw volume n (j + 1)).toReal = (uniformTableSize 1 one_pos (n - 1) j).toReal := by
  rw [minimalCladeLaw_volume hn, PMF.map_apply, tsum_eq_single j (fun a ha ↦ ?_), ite_eq_left rfl]
  exact ite_eq_right (by omega)

/-- Two individuals: the minimal clade is the whole sample. -/
example : (minimalCladeLaw volume 2 2).toReal = 1 := by
  rw [minimalCladeLaw_volume_apply le_rfl, uniformTableSize_one_apply le_rfl le_rfl]
  simp [e0]

/-- Three individuals: `X_3` is `2` or `3`, each with probability `1/2`. -/
example : (minimalCladeLaw volume 3 2).toReal = 1 / 2 ∧
    (minimalCladeLaw volume 3 3).toReal = 1 / 2 := by
  rw [minimalCladeLaw_volume_apply (by norm_num), minimalCladeLaw_volume_apply (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [e0, e1]

/-- Four individuals: `P(X_4 = 2, 3, 4) = 5/12, 1/4, 1/3`. -/
example : (minimalCladeLaw volume 4 2).toReal = 5 / 12 ∧
    (minimalCladeLaw volume 4 3).toReal = 1 / 4 ∧
    (minimalCladeLaw volume 4 4).toReal = 1 / 3 := by
  rw [minimalCladeLaw_volume_apply (by norm_num), minimalCladeLaw_volume_apply (by norm_num),
    minimalCladeLaw_volume_apply (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [e0, e1, e2]

/-- A minimal clade always contains another individual. -/
example {n : ℕ} (hn : 2 ≤ n) : minimalCladeLaw volume n 1 = 0 := by
  by_contra h
  have := support_minimalCladeLaw_volume hn ((PMF.mem_support_iff _ _).2 h)
  simp at this

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.MinimalClade
