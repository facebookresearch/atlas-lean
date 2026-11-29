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

Small sample sizes, compared with a direct first-jump computation from the rates
`λ_{b,k} = (k - 2)! (b - k)! / (b - 1)!`: for two individuals the minimal clade is the whole
sample; for three, the next jump merges a given pair with probability `1/4` and all three with
probability `1/4`, so `P(X_3 = 2) = P(X_3 = 3) = 1/2`; for four, the law is `5/12, 1/4, 1/3` on
`2, 3, 4`, for a given individual and for a uniformly chosen one. A minimal clade is never a
single individual. A hand-computed value along a concrete step sequence: when the first jump
merges every block, the minimal clade is the whole sample.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Biology.PopulationGenetics.Coalescent.MinimalClade

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.MinimalClade
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

private lemma sum_crp_toReal (n : ℕ) :
    ∑ π : Finpartition (univ : Finset (Fin n)), (crp 1 one_pos n π).toReal = 1 := by
  have h := (crp 1 one_pos n).tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, h, ENNReal.toReal_one]

/-- `e_0 = 1`, directly from the process. -/
private lemma e0 : meanInvTablesAddOne 0 = 1 := by
  have h0 : ∀ π : Finpartition (univ : Finset (Fin 0)), #π.parts = 0 := fun π ↦
    card_eq_zero.2 (Finpartition.parts_eq_empty_iff.2 (by simp))
  simp_rw [meanInvTablesAddOne, h0, Nat.cast_zero, zero_add, div_one]
  exact sum_crp_toReal 0

/-- `e_1 = 1 / 2`, directly from the process. -/
private lemma e1 : meanInvTablesAddOne 1 = 1 / 2 := by
  have h1 : ∀ π : Finpartition (univ : Finset (Fin 1)), #π.parts = 1 := fun π ↦ by
    have hle := π.card_parts_le_card
    have hpos := (π.parts_nonempty (by simp)).card_pos
    simp only [card_univ, Fintype.card_fin] at hle
    omega
  simp_rw [meanInvTablesAddOne, h1, ← sum_div, sum_crp_toReal]
  norm_num

/-- `e_2 = 5 / 12`, from the normalisation. -/
private lemma e2 : meanInvTablesAddOne 2 = 5 / 12 := by
  have h := sum_meanInvTablesAddOne_div (n := 3) (by norm_num)
  rw [show Icc 1 3 = {1, 2, 3} by rfl, sum_insert (by decide), sum_pair (by norm_num)] at h
  norm_num [e0, e1] at h
  linarith

private lemma law_apply (n j : ℕ) :
    (((uniformTableSize 1 one_pos (n - 1)).map (· + 1)).toMeasure {j + 1}).toReal =
      (uniformTableSize 1 one_pos (n - 1) j).toReal := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
    tsum_eq_single j (fun a ha ↦ ?_), ite_eq_left rfl]
  exact ite_eq_right (by omega)

private lemma prob_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (j : ℕ) :
    (inputMeasure volume n {ω | minimalCladeSize i ω = j + 1}).toReal =
      (uniformTableSize 1 one_pos (n - 1) j).toReal := by
  rw [← law_apply n, ← map_inputMeasure_minimalCladeSize hn i,
    Measure.map_apply (measurable_minimalCladeSize i) (measurableSet_singleton _)]
  rfl

/-- Two individuals: the minimal clade is the whole sample. -/
example : (inputMeasure volume 2 {ω | minimalCladeSize (0 : Fin 2) ω = 2}).toReal = 1 := by
  rw [prob_eq le_rfl 0 1, uniformTableSize_one_apply le_rfl le_rfl]
  simp [e0]

/-- Three individuals: `X_3` is `2` or `3`, each with probability `1/2`. -/
example (i : Fin 3) : (inputMeasure volume 3 {ω | minimalCladeSize i ω = 2}).toReal = 1 / 2 ∧
    (inputMeasure volume 3 {ω | minimalCladeSize i ω = 3}).toReal = 1 / 2 := by
  rw [prob_eq (by norm_num) i 1, prob_eq (by norm_num) i 2,
    uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [e0, e1]

/-- Four individuals: `P(X_4 = 2, 3, 4) = 5/12, 1/4, 1/3`. -/
example (i : Fin 4) : (inputMeasure volume 4 {ω | minimalCladeSize i ω = 2}).toReal = 5 / 12 ∧
    (inputMeasure volume 4 {ω | minimalCladeSize i ω = 3}).toReal = 1 / 4 ∧
    (inputMeasure volume 4 {ω | minimalCladeSize i ω = 4}).toReal = 1 / 3 := by
  rw [prob_eq (by norm_num) i 1, prob_eq (by norm_num) i 2, prob_eq (by norm_num) i 3,
    uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [e0, e1, e2]

/-- A uniformly chosen individual of four: `P(X_4 = 4) = 1/3`. -/
example : ((individualMeasure volume 4).map (fun p ↦ minimalCladeSize p.1 p.2) {4}).toReal =
    1 / 3 := by
  rw [map_individualMeasure_minimalCladeSize (by norm_num), law_apply 4 3,
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [e0]

/-- A minimal clade always contains another individual. -/
example {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∀ᵐ p ∂individualMeasure volume n, minimalCladeSize p.1 p.2 ≠ 1 := by
  filter_upwards [(minimalClade_bolthausenSznitman.1 n hn).1] with p hp
  have := hp.1
  omega

/-- When the first jump merges every block, the minimal clade of every individual of three is
the whole sample. -/
example (i : Fin 3) :
    minimalCladeSize i (fun _ ↦ ((fun _ ↦ ⊤ : SamplePartition 3 → SamplePartition 3), 1)) = 3 := by
  have h : (⊤ : SamplePartition 3).part i = univ :=
    mem_singleton.1 (Finpartition.parts_top_subset _ ((Finpartition.part_mem _).2 (mem_univ i)))
  have hb : (⊥ : SamplePartition 3).part i = {i} :=
    Finpartition.part_eq_of_mem _ (by simp [Finpartition.parts_bot]) (mem_singleton_self i)
  have hne : (univ : Finset (Fin 3)) ≠ {i} := by
    intro h'
    have := congrArg Finset.card h'
    simp at this
  simp [minimalCladeSize, ctmcJumpPrefix, ctmcJumpChain, minimalClade, List.range_succ, h, hb,
    hne]

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.MinimalClade
