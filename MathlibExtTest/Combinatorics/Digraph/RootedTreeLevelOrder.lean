/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.RootedTreeLevelOrder
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for children of the first vertices of a rooted tree in level order

The examples build an outbreak of four cases listed by generation, check the hypotheses on it,
apply the bound with and without equality, and show that a listing that puts a case before its
infector can reach `n - 1` with more than `n` cases, so admits no generation order.
-/

open Digraph Finset

namespace MathlibExtTest.Combinatorics.RootedTreeLevelOrder

/-- An outbreak of four cases listed by generation: case `0` infects cases `1` and `2`, and
case `1` infects case `3`. -/
private def outbreak : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ j = 3)

private instance : DecidableRel outbreak.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ j = 3)))

/-- The generations of the four cases, counted from `1` for the index case. -/
private def generation : Fin 4 → ℕ := ![1, 2, 2, 3]

/-- The outbreak is a rooted tree with the index case `0` as its root. -/
private theorem outbreak_isRootedTree : outbreak.IsRootedTree 0 := by
  refine isRootedTree_iff.mpr ⟨by decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · fin_cases v
    · exact (hv rfl).elim
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  · have h01 : outbreak.Adj 0 1 := by decide
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact .single (by decide)
    · exact .tail (.single h01) (by decide)

/-- The generation increases by one along each transmission. -/
private theorem generation_adj : ∀ ⦃u v⦄, outbreak.Adj u v → generation v = generation u + 1 := by
  decide

/-- The cases are listed in order of generation. -/
private theorem generation_monotone : Monotone generation := by
  unfold Monotone
  decide

/-- Non-vacuity: the hypotheses hold, and for the first two cases the bound is strict, as the
outbreak has more than two cases (their offspring are `2` and `1`). -/
example : 2 - 1 ≤ ∑ i : Fin 2, #{j | outbreak.Adj (Fin.castLE (by norm_num) i) j} ∧
    ∑ i : Fin 2, #{j | outbreak.Adj (Fin.castLE (by norm_num) i) j} ≠ 2 - 1 := by
  obtain ⟨h, -, hiff, -⟩ := outbreak_isRootedTree.sub_one_le_sum_card_children generation_adj
    generation_monotone (n := 2) (by norm_num) (by norm_num)
  exact ⟨h, fun heq ↦ absurd (hiff.mp heq) (by norm_num)⟩

/-- The direct count for the first two cases: `2 + 1 = 3`. -/
example : ∑ i : Fin 2, #{j | outbreak.Adj (Fin.castLE (by norm_num) i) j} = 3 := by
  decide

/-- Equality: all four cases have together `4 - 1 = 3` offspring, so mean offspring `3 / 4`. -/
example : ((∑ i : Fin 4, (#{j | outbreak.Adj (Fin.castLE le_rfl i) j} : ℝ)) / 4 =
    ((4 : ℝ) - 1) / 4) := by
  have h := (outbreak_isRootedTree.sub_one_le_sum_card_children generation_adj
    generation_monotone (n := 4) (by norm_num) le_rfl).2.2.2
  exact_mod_cast h.mpr rfl

/-- A listing that puts case `1` before its infector, case `2`: case `0` infects case `2`, which
infects case `1`. -/
private def misordered : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

private instance : DecidableRel misordered.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- Counterexample without the listing by generation: the first two cases of this listing have
together `1 = 2 - 1` offspring although the outbreak has three cases, so by the theorem no
generation function puts this listing in order of generation. -/
example : ∑ i : Fin 2, #{j | misordered.Adj (Fin.castLE (by norm_num) i) j} = 2 - 1 ∧
    ¬ ∃ gen : Fin 3 → ℕ, (∀ ⦃u v⦄, misordered.Adj u v → gen v = gen u + 1) ∧ Monotone gen := by
  have hsum : ∑ i : Fin 2, #{j | misordered.Adj (Fin.castLE (by norm_num) i) j} = 2 - 1 := by
    decide
  refine ⟨hsum, fun ⟨gen, hgen, hmono⟩ ↦ ?_⟩
  have hG : misordered.IsRootedTree 0 := by
    refine isRootedTree_iff.mpr ⟨by decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v
      · exact (hv rfl).elim
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    · have h02 : misordered.Adj 0 2 := by decide
      fin_cases v
      · exact .refl
      · exact .tail (.single h02) (by decide)
      · exact .single h02
  have := ((hG.sub_one_le_sum_card_children hgen hmono (n := 2) (by norm_num)
    (by norm_num)).2.2.1).mp hsum
  norm_num at this

end MathlibExtTest.Combinatorics.RootedTreeLevelOrder
