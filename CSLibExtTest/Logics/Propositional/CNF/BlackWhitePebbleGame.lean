/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.BlackWhitePebbleGame
import Mathlib.Data.Fin.VecNotation

/-! Tests for the black-white pebble game: explicit pebblings of a fork, a lower bound from
the rule for black pebbles, and both prices of the fork. -/

namespace Cslib.Logic.LegacyPL.Pebbling.BlackWhitePebbleGameTests

private def predecessors (v : Fin 3) : Finset (Fin 3) := if v = 2 then {0, 1} else ∅

-- Two sources `0` and `1` with edges to the sink `2`, as a `Dag 3` of a pebbling contradiction.
private def fork : Dag 3 where
  pred := predecessors
  rank := Fin.val
  rank_lt {u v} := (by decide : ∀ u v : Fin 3, u ∈ predecessors v → u.val < v.val) u v
  indegree := by decide
  sink := 2
  sink_no_edge := by decide
  eq_sink := by decide

private abbrev G : Digraph (Fin 3) := fork.toDigraph

private instance : DecidableRel G.Adj := fun u v =>
  inferInstanceAs (Decidable (u ∈ predecessors v))

private def cfg (B W : Finset (Fin 3)) (h : Disjoint B W := by decide) :
    PebbleConfiguration (Fin 3) :=
  ⟨B, W, h⟩

-- Moves between explicit configurations are decidable.
private instance (P Q : PebbleConfiguration (Fin 3)) : Decidable (PebbleMove G P Q) := by
  unfold PebbleMove
  infer_instance

-- A white pebble may be placed on the sink at once, but not removed while `0` and `1` are empty.
example : PebbleMove G (cfg ∅ ∅) (cfg ∅ {2}) := by decide

example : ¬ PebbleMove G (cfg ∅ {2}) (cfg ∅ ∅) := by decide

-- A black pebble can be placed on the sink only when both sources carry pebbles.
example : ¬ PebbleMove G (cfg {0} ∅) (cfg {0, 2} ∅) := by decide

example : PebbleMove G (cfg {0} {1}) (cfg {0, 2} {1}) := by decide

-- A complete black pebbling with space 3: `∅, {0}, {0, 1}, {0, 1, 2}, {1, 2}, {2}`.
private def blackPebbling : BlackWhitePebbling G 2 where
  time := 5
  config := ![cfg ∅ ∅, cfg {0} ∅, cfg {0, 1} ∅, cfg {0, 1, 2} ∅, cfg {1, 2} ∅, cfg {2} ∅]
  config_zero_black := rfl
  config_zero_white := rfl
  config_last_black := rfl
  config_last_white := rfl
  move := by decide

private theorem blackPebbling_isBlack : blackPebbling.IsBlack := by
  unfold BlackWhitePebbling.IsBlack
  decide

private theorem blackPebbling_space : blackPebbling.space = 3 := by
  unfold BlackWhitePebbling.space
  decide

-- A complete black-white pebbling with white pebbles on the sources: `(∅, ∅), (∅, {0}),
-- (∅, {0, 1}), ({2}, {0, 1}), ({2}, {1}), ({2}, ∅)`.
private def whitePebbling : BlackWhitePebbling G 2 where
  time := 5
  config := ![cfg ∅ ∅, cfg ∅ {0}, cfg ∅ {0, 1}, cfg {2} {0, 1}, cfg {2} {1}, cfg {2} ∅]
  config_zero_black := rfl
  config_zero_white := rfl
  config_last_black := rfl
  config_last_white := rfl
  move := by decide

example : ¬ whitePebbling.IsBlack := by
  unfold BlackWhitePebbling.IsBlack
  decide

example : whitePebbling.space = 3 := by
  unfold BlackWhitePebbling.space
  decide

-- In every complete pebbling, a black pebble is placed on the target `z` at some step.
private theorem exists_place_target {V : Type*} [DecidableEq V] {H : Digraph V} {z : V}
    (P : BlackWhitePebbling H z) :
    ∃ t : Fin P.time, z ∉ (P.config t.castSucc).black ∪ (P.config t.castSucc).white ∧
      (∀ u, H.Adj u z → u ∈ (P.config t.castSucc).black ∪ (P.config t.castSucc).white) ∧
      (P.config t.succ).black = insert z (P.config t.castSucc).black ∧
      (P.config t.succ).white = (P.config t.castSucc).white := by
  classical
  let S := Finset.univ.filter fun t : Fin (P.time + 1) => z ∉ (P.config t).black
  have hS : S.Nonempty := ⟨0, by simp [S, P.config_zero_black]⟩
  let t₀ := S.max' hS
  have ht₀ : z ∉ (P.config t₀).black := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hlast : t₀ ≠ Fin.last P.time := fun h => ht₀ (by simp [h, P.config_last_black])
  obtain ⟨s, hs⟩ := Fin.exists_castSucc_eq.mpr hlast
  have hsucc : z ∈ (P.config s.succ).black := by
    by_contra h
    have : s.succ ≤ t₀ := S.le_max' _ (by simp [S, h])
    exact absurd (hs ▸ Fin.castSucc_lt_succ) (not_lt.mpr this)
  rw [← hs] at ht₀
  obtain ⟨v, h1 | h2 | h3 | h4⟩ := P.move s
  · obtain ⟨hv, hpred, hB, hW⟩ := h1
    have hvz : v = z := by
      rw [hB, Finset.mem_insert] at hsucc
      exact (hsucc.resolve_right ht₀).symm
    subst hvz
    exact ⟨s, hv, hpred, hB, hW⟩
  · exact absurd (Finset.mem_of_mem_erase (h2.2.1 ▸ hsucc)) ht₀
  · exact absurd (h3.2.1 ▸ hsucc) ht₀
  · exact absurd (h4.2.2.1 ▸ hsucc) ht₀

-- Every complete black-white pebbling of the fork has space at least 3.
private theorem three_le_space (P : BlackWhitePebbling G 2) : 3 ≤ P.space := by
  obtain ⟨t, hz, hpred, hB, hW⟩ := exists_place_target P
  refine le_trans ?_ (P.card_le_space t.succ)
  rw [hB, hW]
  have h0 := hpred 0 (by decide)
  have h1 := hpred 1 (by decide)
  have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆
      insert 2 (P.config t.castSucc).black ∪ (P.config t.castSucc).white := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_union.mpr ((Finset.mem_union.mp h0).imp (Finset.mem_insert_of_mem) id)
    · exact Finset.mem_union.mpr ((Finset.mem_union.mp h1).imp (Finset.mem_insert_of_mem) id)
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  exact le_trans (by decide) (Finset.card_le_card hsub)

-- Both prices of the fork are 3.
example : bwPebblingPrice G 2 = 3 ∧ blackPebblingPrice G 2 = 3 := by
  obtain ⟨hbw, hb⟩ := isLeast_bwPebblingPrice_and_blackPebblingPrice
    fork.wellFounded_toDigraph_adj (2 : Fin 3)
  obtain ⟨P, hP⟩ := hbw.1
  obtain ⟨Q, -, hQ⟩ := hb.1
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (hbw.2 ⟨blackPebbling, rfl⟩).trans blackPebbling_space.le
  · exact (three_le_space P).trans hP.le
  · exact (hb.2 ⟨blackPebbling, blackPebbling_isBlack, rfl⟩).trans blackPebbling_space.le
  · exact (three_le_space Q).trans hQ.le

end Cslib.Logic.LegacyPL.Pebbling.BlackWhitePebbleGameTests
