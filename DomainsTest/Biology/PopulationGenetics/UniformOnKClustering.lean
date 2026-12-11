/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.UniformOnKClustering

/-!
# Tests for uniform-on-K Dirichlet clustering

A four-sequence, two-site alignment with two variants at each site exercises partition
counts, admissible and excluded priors, count likelihoods, Dirichlet integration,
posterior normalization, the Stirling maximum, and restriction of polymorphic sites.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.UniformOnKClustering

open WantedExt.Biology.UniformOnKClusteringWanted MeasureTheory

private def alignment : Alignment 4 2 (fun _ ↦ 1) :=
  fun i j ↦ if i.val = j.val then 0 else 1

private def parameters : (j : Fin 2) → Fin 2 → ℝ :=
  fun _ a ↦ if a = 0 then 1 else 2

private theorem parameters_pos : ∀ j a, 0 < parameters j a := by
  intro j a
  unfold parameters
  split_ifs <;> norm_num

private abbrev singleBlock : Partition 4 :=
  Finpartition.indiscrete (by exact Finset.univ_nonempty.ne_empty)

example : (partitionsWith 4 2).card = 7 ∧ (partitionsWith 4 3).card = 6 ∧
    (partitionsWith 4 0).card = 0 ∧ (partitionsWith 4 5).card = 0 := by
  have h := (uniformOnK_dirichlet_clustering 4 2 3 (fun _ ↦ 1) alignment parameters
    (by decide) (by decide) parameters_pos).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h' := (h 2).1
    norm_num only [Nat.stirlingSecond] at h'
    exact h'
  · have h' := (h 3).1
    norm_num only [Nat.stirlingSecond] at h'
    exact h'
  · have h' := (h 0).1
    norm_num only [Nat.stirlingSecond] at h'
    exact h'
  · have h' := (h 5).1
    norm_num only [Nat.stirlingSecond] at h'
    exact h'

example : partitionPrior 3 singleBlock = 1 / 3 ∧
    partitionPrior 3 (⊥ : Partition 4) = 0 := by
  norm_num [partitionPrior, singleBlock, Finpartition.card_bot, Nat.stirlingSecond]

example : (∑ S ∈ partitionsWith 4 2, partitionPrior 3 S) = 1 / 3 ∧
    ∀ S ∈ partitionsWith 4 2, partitionPrior 3 S = 1 / 21 := by
  have h := (uniformOnK_dirichlet_clustering 4 2 3 (fun _ ↦ 1) alignment parameters
    (by decide) (by decide) parameters_pos).2.2.2.2.1 2 (by decide)
  constructor
  · norm_num at h ⊢
    exact h.1
  · intro S hS
    have h' := h.2 S hS
    norm_num [Nat.stirlingSecond, div_eq_mul_inv] at h'
    linarith

example : siteCount alignment Finset.univ 0 = 4 ∧
    siteCount alignment {0, 2, 3} 0 = 3 := by
  have h := (uniformOnK_dirichlet_clustering 4 2 3 (fun _ ↦ 1) alignment parameters
    (by decide) (by decide) parameters_pos).2.2.1
  constructor
  · simpa using h Finset.univ 0
  · simpa using h {0, 2, 3} 0

example : sequenceLikelihood alignment singleBlock (fun _ _ a ↦ if a = 0 then 1 / 4 else 3 / 4) =
    ENNReal.ofReal (1 / 4 : ℝ) ^ 2 * ENNReal.ofReal (3 / 4 : ℝ) ^ 6 := by
  have h := (uniformOnK_dirichlet_clustering 4 2 3 (fun _ ↦ 1) alignment parameters
    (by decide) (by decide) parameters_pos).2.2.2.2.2.2.1 singleBlock
      (fun _ _ a ↦ if a = 0 then 1 / 4 else 3 / 4)
  have hv : ∀ (j a : Fin 2), variantCount alignment Finset.univ j a =
      if a = 0 then 1 else 3 := by decide
  rw [h]
  have hparts : singleBlock.parts = {Finset.univ} := rfl
  let c : singleBlock.parts := ⟨Finset.univ, by rw [hparts]; simp⟩
  have : Subsingleton singleBlock.parts := ⟨fun a b ↦ Subtype.ext (by
    have ha : a.val = Finset.univ := by simpa only [hparts, Finset.mem_singleton] using a.property
    have hb : b.val = Finset.univ := by simpa only [hparts, Finset.mem_singleton] using b.property
    exact ha.trans hb.symm)⟩
  rw [Fintype.prod_subsingleton _ c]
  simp only [c, hv]
  norm_num [Fin.prod_univ_succ]
  ring

example : IsProbabilityMeasure (frequencyPrior parameters singleBlock) ∧
    marginalLikelihood alignment parameters singleBlock =
      ENNReal.ofReal (gammaLikelihood alignment parameters singleBlock) ∧
    0 < evidence alignment parameters 3 ∧
    (∑ S : Partition 4, posterior alignment parameters 3 S) = 1 := by
  have h := uniformOnK_dirichlet_clustering 4 2 3 (fun _ ↦ 1) alignment parameters
    (by decide) (by decide) parameters_pos
  exact ⟨h.2.2.2.2.2.2.2.1 singleBlock, h.2.2.2.2.2.2.2.2.1 singleBlock,
    h.2.2.2.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.2.2.1.2.2.1⟩

example : ∀ S : Partition 4, posterior alignment parameters 3 S =
    (evidence alignment parameters 3)⁻¹ *
      (marginalLikelihood alignment parameters S).toReal * partitionPrior 3 S := by
  exact (uniformOnK_dirichlet_clustering 4 2 3 (fun _ ↦ 1) alignment parameters
    (by decide) (by decide) parameters_pos).2.2.2.2.2.2.2.2.2.1.2.2.2

example : ∃ m : ℕ, m = 2 ∧
    StrictMonoOn (Nat.stirlingSecond 4) (Set.Icc 1 m) ∧
    AntitoneOn (Nat.stirlingSecond 4) (Set.Icc m 4) := by
  obtain ⟨m, hm, hmn, hmax, _, hstrict, hanti, _⟩ :=
    (uniformOnK_dirichlet_clustering 4 2 3 (fun _ ↦ 1) alignment parameters
      (by decide) (by decide) parameters_pos).2.2.2.2.2.2.2.2.2.2.1
  have hm2 := hmax 2 (by constructor <;> decide)
  interval_cases m <;> norm_num [Nat.stirlingSecond] at hm2
  exact ⟨2, rfl, hstrict, hanti⟩

example : polymorphicSites alignment {0, 1, 2} = Finset.univ ∧
    polymorphicSites alignment {2, 3} = ∅ := by
  classical
  constructor
  · apply Finset.eq_univ_of_forall
    intro j
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, 0, by simp, 1, by simp, ?_⟩
    fin_cases j <;> decide
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨_, i, hi, i', hi', hne⟩ := Finset.mem_filter.mp hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> fin_cases j <;>
      simp [alignment] at hne

example : (polymorphicSites alignment {0, 1, 2}).card ≤
    (polymorphicSites alignment Finset.univ).card := by
  exact ((uniformOnK_dirichlet_clustering 4 2 3 (fun _ ↦ 1) alignment parameters
    (by decide) (by decide) parameters_pos).2.2.2.2.2.2.2.2.2.2.2.2 {0, 1, 2}).2

end DomainsTest.Biology.PopulationGenetics.UniformOnKClustering
