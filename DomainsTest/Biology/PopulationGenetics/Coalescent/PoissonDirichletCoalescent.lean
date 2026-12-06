/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PoissonDirichletCoalescent
public import MathlibExt.Combinatorics.Finpartition.Card
public import MathlibExt.Combinatorics.Finpartition.MultiMerge

/-!
# Tests for the Poisson–Dirichlet(α, 0)-coalescent

Two genes: from the two singletons, the two blocks merge with probability `p_{2;2;0} = 1 - α`
(Eldon 2026, after Eq. (12)) and stay apart with probability `α`, which add up to `1`; the
one-block partition is absorbing, and it never splits back. Three genes: from the three
singletons, the triple merger has probability `p_{3;3;0} = (1 - α) (2 - α) / 2`, each merger of
two of them that leaves the third untouched has probability `p_{3;2;1} = α (1 - α) / 2`, and
nothing merges with probability `α ^ 2`; over the five partitions of three genes these add up to
`1`. For `0 ≤ α ≤ 1` the entries are nonnegative.
-/

@[expose] public section

open Finset

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PoissonDirichletCoalescent

open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open Domains.Biology.PopulationGenetics.Coalescent.PoissonDirichletCoalescent

/-- The one-block partition of a nonempty sample has the whole sample as its only block. -/
theorem top_parts (n : ℕ) [NeZero n] : (⊤ : SamplePartition n).parts = {univ} := by
  have hsub := Finpartition.parts_top_subset (univ : Finset (Fin n))
  obtain ⟨B, hB⟩ := Finpartition.parts_nonempty (⊤ : SamplePartition n)
    (by simp [← Finset.nonempty_iff_ne_empty, univ_nonempty])
  obtain rfl : B = univ := mem_singleton.1 (hsub hB)
  exact Subset.antisymm hsub (singleton_subset_iff.2 hB)

/-- The partition into singletons of `n` genes has `n` blocks, all inside the whole sample. -/
theorem mergedCount_bot_univ (n : ℕ) : mergedCount (⊥ : SamplePartition n) univ = n := by
  rw [mergedCount, filter_true_of_mem fun A _ => subset_univ A, Finpartition.card_bot, card_univ,
    Fintype.card_fin]

/-- **`p_{2; 2; 0} = 1 - α`**: two blocks merge with probability `1 - α`. -/
theorem transitionMatrix_two_bot_top (α : ℝ) : transitionMatrix α 2 ⊥ ⊤ = 1 - α := by
  simp [transitionMatrix, top_parts, mergedCount_bot_univ, descPochhammer_one]
  ring

/-- Two blocks stay apart with probability `α`. -/
theorem transitionMatrix_two_bot_bot (α : ℝ) : transitionMatrix α 2 ⊥ ⊥ = α := by
  rw [transitionMatrix_self, Finpartition.card_bot, card_univ, Fintype.card_fin]
  simp

/-- The one-block partition is absorbing. -/
example (α : ℝ) : transitionMatrix α 2 ⊤ ⊤ = 1 := by
  rw [transitionMatrix_self, top_parts]
  simp

/-- A block never splits: the one-block partition does not go back to the singletons. -/
example (α : ℝ) : transitionMatrix α 2 ⊤ ⊥ = 0 := by
  refine transitionMatrix_of_not_le α fun h => ?_
  have h12 := Finpartition.card_mono h
  rw [Finpartition.card_bot, top_parts, card_univ, Fintype.card_fin, card_singleton] at h12
  omega

/-- From the two singletons, merging and staying apart have total probability `1`. -/
example (α : ℝ) : transitionMatrix α 2 ⊥ ⊤ + transitionMatrix α 2 ⊥ ⊥ = 1 := by
  rw [transitionMatrix_two_bot_top, transitionMatrix_two_bot_bot]
  ring

/-- **`p_{3; 3; 0} = (1 - α) (2 - α) / 2`**: the three singletons merge into one block with
probability `(1 - α) (2 - α) / 2!`. -/
theorem transitionMatrix_three_bot_top (α : ℝ) :
    transitionMatrix α 3 ⊥ ⊤ = (1 - α) * (2 - α) / 2 := by
  simp [transitionMatrix, top_parts, mergedCount_bot_univ, descPochhammer_eval_eq_prod_range,
    prod_range_succ]
  ring

/-- Nothing merges among three singletons with probability `α ^ 2`. -/
theorem transitionMatrix_three_bot_bot (α : ℝ) : transitionMatrix α 3 ⊥ ⊥ = α ^ 2 := by
  rw [transitionMatrix_self, Finpartition.card_bot, card_univ, Fintype.card_fin]

/-- The partition of three genes that merges genes `0` and `1` and leaves gene `2` alone. -/
def pair01 : SamplePartition 3 := Finpartition.mergeParts ⊥ {{0}, {1}} (by decide) ⟨{0}, by simp⟩

/-- The partition of three genes that merges genes `0` and `2` and leaves gene `1` alone. -/
def pair02 : SamplePartition 3 := Finpartition.mergeParts ⊥ {{0}, {2}} (by decide) ⟨{0}, by simp⟩

/-- The partition of three genes that merges genes `1` and `2` and leaves gene `0` alone. -/
def pair12 : SamplePartition 3 := Finpartition.mergeParts ⊥ {{1}, {2}} (by decide) ⟨{1}, by simp⟩

/-- **`p_{3; 2; 1} = α (1 - α) / 2`**: from three singletons, a partition with a block `A` of two
genes and a block `B` of one is reached with probability `α (1 - α) / 2`, a collision of `r = 1`
group of `k_1 = 2` blocks that leaves `s = 1` block untouched. -/
theorem transitionMatrix_three_bot_pair (α : ℝ) (π : SamplePartition 3) {A B : Finset (Fin 3)}
    (hAB : A ≠ B) (hparts : π.parts = {A, B}) (hA : mergedCount ⊥ A = 2)
    (hB : mergedCount ⊥ B = 1) : transitionMatrix α 3 ⊥ π = α * (1 - α) / 2 := by
  simp [transitionMatrix, hparts, hAB, hA, hB, card_pair hAB, descPochhammer_one]
  ring

/-- Merging genes `0` and `1` and leaving gene `2` alone has probability `α (1 - α) / 2`. -/
example (α : ℝ) : transitionMatrix α 3 ⊥ pair01 = α * (1 - α) / 2 :=
  transitionMatrix_three_bot_pair α pair01 (A := {0, 1}) (B := {2}) (by decide) (by decide)
    (by decide) (by decide)

/-- The five partitions of three genes: there are `Nat.bell 3 = 5` of them
(`Finpartition.card_eq_bell`), and these five are distinct. -/
theorem univ_three : (univ : Finset (SamplePartition 3)) = {⊥, pair01, pair02, pair12, ⊤} := by
  have hbell : Nat.bell 3 = 5 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [sum_range_succ]
  have hcard : #({⊥, pair01, pair02, pair12, ⊤} : Finset (SamplePartition 3)) = 5 := by decide
  refine (eq_univ_of_card _ ?_).symm
  rw [hcard, Finpartition.card_eq_bell, card_univ, Fintype.card_fin, hbell]

/-- **Row sum for three genes.** From three singletons the transition probabilities add up to
`1`: `α ^ 2 + 3 α (1 - α) / 2 + (1 - α) (2 - α) / 2 = 1`, over the singletons, the three
partitions with one pair, and the one-block partition. -/
example (α : ℝ) : ∑ π, transitionMatrix α 3 ⊥ π = 1 := by
  rw [univ_three, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton, transitionMatrix_three_bot_bot,
    transitionMatrix_three_bot_pair α pair01 (A := {0, 1}) (B := {2}) (by decide) (by decide)
      (by decide) (by decide),
    transitionMatrix_three_bot_pair α pair02 (A := {0, 2}) (B := {1}) (by decide) (by decide)
      (by decide) (by decide),
    transitionMatrix_three_bot_pair α pair12 (A := {1, 2}) (B := {0}) (by decide) (by decide)
      (by decide) (by decide),
    transitionMatrix_three_bot_top]
  ring

/-- For `0 ≤ α ≤ 1` the entries are nonnegative. -/
example {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (π π' : SamplePartition 4) :
    0 ≤ transitionMatrix α 4 π π' :=
  transitionMatrix_nonneg h0 h1 π π'

end DomainsTest.Biology.PopulationGenetics.Coalescent.PoissonDirichletCoalescent
