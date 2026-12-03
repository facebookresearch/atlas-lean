/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.SampleGenealogy

/-! Tests for the coalescent tree of a sample: the ancestral partition of an explicit sample, the
sample tree probability at the founding population and for a population too small to sample,
the block counts of the extreme partitions, and Johnston's expression for a single time. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.SampleGenealogy

open ProbabilityTheory.SizeDependentBranching

/-- The population `{[0], [1]}` and a sample of three of its descendants: `[0, 0]` and `[0, 1]`
descend from `[0]`, `[1]` from itself. -/
def pop : Finset (List ℕ) := {[0], [1]}

/-- The sample `([0, 0], [0, 1], [1])`. -/
def sample : Fin 3 → List ℕ := ![[0, 0], [0, 1], [1]]

theorem unique_ancestor : ∀ i, ∃! u, u ∈ pop ∧ u <+: sample i := by
  intro i
  fin_cases i
  · refine ⟨[0], ⟨by decide, by decide⟩, fun u ⟨hu, hpre⟩ ↦ ?_⟩
    simp only [pop, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rfl
    · exact absurd hpre (by decide)
  · refine ⟨[0], ⟨by decide, by decide⟩, fun u ⟨hu, hpre⟩ ↦ ?_⟩
    simp only [pop, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rfl
    · exact absurd hpre (by decide)
  · refine ⟨[1], ⟨by decide, by decide⟩, fun u ⟨hu, hpre⟩ ↦ ?_⟩
    simp only [pop, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact absurd hpre (by decide)
    · rfl

/-- `[0, 0]` and `[0, 1]` are in the same block: they descend from `[0]`. -/
example : (1 : Fin 3) ∈ (ancestralPartition pop sample).part 0 := by
  rw [mem_part_ancestralPartition_iff_of_unique unique_ancestor]
  exact ⟨[0], by decide, by decide, by decide⟩

/-- `[0, 0]` and `[1]` are not: they have no common ancestor in `{[0], [1]}`. -/
example : (2 : Fin 3) ∉ (ancestralPartition pop sample).part 0 := by
  rw [mem_part_ancestralPartition_iff_of_unique unique_ancestor]
  show ¬ ∃ u ∈ pop, u <+: sample 0 ∧ u <+: sample 2
  decide

/-- At the founding population every sample forms one block, so for a single time `0` at which
the population is `{[]}`, and at least `m` individuals alive at time `T`, the sample tree
probability of the one-block partition is `1`. -/
example {m : ℕ} (𝒩 : ℝ≥0 → Finset (List ℕ)) (T : ℝ≥0) (h0 : 𝒩 0 = {[]})
    (hm : m ≤ (𝒩 T).card) :
    sampleTreeProb (m := m) (r := 0) 𝒩 T (fun _ ↦ 0) (fun _ ↦ ⊤) = 1 := by
  have hne : Nonempty (Fin m ↪ 𝒩 T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  have hcard : (Nat.card (Fin m ↪ 𝒩 T) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (Fin m ↪ 𝒩 T) := Nat.card_pos
    exact_mod_cast this.ne'
  rw [sampleTreeProb, div_eq_one_iff_eq hcard]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ ?_)]
  intro k
  rw [h0, ancestralPartition_root]

/-- With fewer than `m` individuals alive there is no sample. -/
example (𝒩 : ℝ≥0 → Finset (List ℕ)) (T : ℝ≥0) (t : Fin 2 → ℝ≥0)
    (γ : Fin 2 → Finpartition (Finset.univ : Finset (Fin 3))) (h : 𝒩 T = {[], [0]}) :
    sampleTreeProb 𝒩 T t γ = 0 :=
  sampleTreeProb_of_lt 𝒩 T t γ (by simp [h])

/-- Every one of the `m` singletons of the finest partition lies in the whole set. -/
example (m : ℕ) : blockCount (⊥ : Finpartition (Finset.univ : Finset (Fin m))) Finset.univ = m := by
  simp [blockCount]

/-- The partition with one block has one block. -/
example : blockCount (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) Finset.univ = 1 := by
  have : (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).parts = {Finset.univ} := by
    refine Finset.Subset.antisymm (Finpartition.parts_top_subset _) ?_
    rw [Finset.singleton_subset_iff]
    obtain ⟨b, hb⟩ := (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).parts_nonempty
      Finset.univ_nonempty.ne_empty
    have := Finpartition.parts_top_subset _ hb
    rw [Finset.mem_singleton] at this
    exact this ▸ hb
  simp [blockCount, this]

/-- For `m ≥ 1`, the single time `0` and the partition with one block, Johnston's expression is
`(-1)^m / (1 - ψ(∞)) ∫_0^∞ v^{m-1} / (m-1)! ψ^{(m)}(v) dv`. -/
example (rate : ℕ → ℝ≥0) {m : ℕ} (hm : 0 < m) :
    limitTreeProb rate (r := 0) (fun _ ↦ 0)
        (fun _ ↦ (⊤ : Finpartition (Finset.univ : Finset (Fin m)))) =
      (-1) ^ m / (1 - laplaceLimitAtTop rate) *
        ∫ v in Set.Ioi (0 : ℝ), v ^ (m - 1) / (m - 1).factorial *
          iteratedDeriv m (laplaceLimit rate) v := by
  have hne : (Finset.univ : Finset (Fin m)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
    exact Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩
  have : (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts = {Finset.univ} := by
    refine Finset.Subset.antisymm (Finpartition.parts_top_subset _) ?_
    rw [Finset.singleton_subset_iff]
    obtain ⟨b, hb⟩ := (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts_nonempty hne
    have := Finpartition.parts_top_subset _ hb
    rw [Finset.mem_singleton] at this
    exact this ▸ hb
  simp [limitTreeProb, this]

end MathlibExtTest.Probability.BranchingProcess.SampleGenealogy
