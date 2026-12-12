/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ChinesePostman
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open SimpleGraph EdgeIndexedMultigraph Finset
open MathlibExt.Combinatorics.Optimization.TJoin
open scoped NNReal

private def bridge : EdgeIndexedMultigraph Bool Unit where
  ends _ := s(false, true)
  loopless _ v := by cases v <;> decide

private theorem bridgeConnected : bridge.underlying.Connected := by
  constructor
  intro x y
  by_cases h : x = y
  · subst y; exact .refl _
  apply Adj.reachable
  apply bridge.underlying_adj.mpr
  cases x <;> cases y <;> simp_all [bridge]

private theorem bridgeOdd : oddDegreeVertices bridge = univ := by
  ext v
  rw [show (v ∈ oddDegreeVertices bridge) ↔ Odd (bridge.degree v) by simp [oddDegreeVertices]]
  classical
  rw [← bridge.filter_inc_card v]
  cases v <;> simp [inc_iff, bridge]

private theorem empty_not_join : ¬ IsTJoin bridge (oddDegreeVertices bridge) (0 : Multiset Unit) := by
  intro h
  have hh : false ∈ oddDegreeVertices (multisetGraph bridge (0 : Multiset Unit)) := by
    rw [show oddDegreeVertices _ = _ from h, bridgeOdd]; simp
  classical
  have hz : IsEmpty (Multiset.ToType (0 : Multiset Unit)) := ⟨fun x ↦ by
    have hh : x.2.val < 0 := by simpa only [Multiset.count_zero] using x.2.isLt
    exact Nat.not_lt_zero _ hh⟩
  simp [oddDegreeVertices, ← (multisetGraph bridge (0 : Multiset Unit)).filter_inc_card] at hh

-- A bridge of weight seven must be crossed twice in a minimum closed tour.
example : IsLeast {c : ℝ≥0 | ∃ (v : Bool) (p : bridge.IndexedWalk v v),
    (univ : Finset Unit).val ≤ (p.edges : Multiset Unit) ∧
    (Multiset.map (fun _ : Unit ↦ (7 : ℝ≥0)) (p.edges : Multiset Unit)).sum = c} 14 := by
  obtain ⟨J, hJ, _, _, least⟩ := (chinese_postman_via_t_join bridge bridgeConnected (fun _ ↦ 7)).2
  have hn : J.Nonempty := nonempty_iff_ne_empty.mpr fun hz ↦ empty_not_join (by simpa [hz] using hJ)
  obtain ⟨e, he⟩ := hn
  have hu : J = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim e x ▸ he
  simpa [hu, show (7 : ℝ≥0) + 7 = 14 by norm_num] using least

-- The same graph has one terminal pair. Its minimal join must decompose into one path using
-- that edge exactly once, not the two traversals used by the covering tour.
example : ∃ L : List (TerminalPath bridge),
    IsTerminalPairing (oddDegreeVertices bridge) (L.map fun p ↦ (p.src, p.dst)) ∧
    L.length = 1 ∧ (↑(L.flatMap fun p ↦ p.walk.edges) : Multiset Unit) = univ.val := by
  obtain ⟨J, hJ, _, _, _⟩ := (chinese_postman_via_t_join bridge bridgeConnected (fun _ ↦ 1)).2
  have full (K : Finset Unit) (hK : IsTJoin bridge (oddDegreeVertices bridge) K.val) :
      K = univ := by
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr
      (show K ≠ ∅ from fun hz ↦ empty_not_join (by simpa [hz] using hK))
    exact eq_univ_of_forall fun x ↦ Subsingleton.elim e x ▸ he
  obtain ⟨L, hL, hn, hu⟩ := minimal_tJoin_path_partition bridge _ J hJ
    (fun K _ hK ↦ by rw [full K hK]; exact subset_univ _)
  rw [bridgeOdd, card_univ, Fintype.card_bool] at hn
  exact ⟨L, hL, by omega, (full J hJ) ▸ hu⟩

-- Four terminals on the line 0--1--2--3. The routes 0--1--2 and 1--2--3 share edge 1.
private def line : EdgeIndexedMultigraph (Fin 4) (Fin 3) where
  ends e := s(e.castSucc, e.succ)
  loopless e v := by fin_cases e <;> fin_cases v <;> decide

private def leftRoute : TerminalPath line :=
  ⟨0, 2, .cons 0 rfl (.cons 1 rfl (.nil 2)), by decide⟩
private def rightRoute : TerminalPath line :=
  ⟨1, 3, .cons 1 rfl (.cons 2 rfl (.nil 3)), by decide⟩
private def routes := [leftRoute, rightRoute]

private theorem lineConnected : line.underlying.Connected := by
  have step (e : Fin 3) : line.underlying.Reachable e.castSucc e.succ :=
    (line.underlying_adj.mpr ⟨e, rfl⟩).reachable
  have h (v : Fin 4) : line.underlying.Reachable 0 v := by
    fin_cases v
    · exact .refl _
    · exact step 0
    · exact (step 0).trans (step 1)
    · exact ((step 0).trans (step 1)).trans (step 2)
  exact ⟨fun x y ↦ (h x).symm.trans (h y)⟩

example : recoverJoin line routes = {0, 2} := by decide

-- With zero weights these overlapping routes are shortest and the pairing is optimal.
-- Recovery still has to cancel the shared edge; the ordinary union is not the returned join.
example : IsTJoin line univ (({0, 2} : Finset (Fin 3)).val) := by
  have dist0 (a b : Fin 4) : terminalDist line (fun _ ↦ 0) a b = 0 := by
    obtain ⟨p, _, heq, _⟩ := exists_shortest_terminal_path line lineConnected (fun _ ↦ 0) a b
    simpa using heq.symm
  have hp : IsTerminalPairing univ (routes.map fun p ↦ (p.src, p.dst)) := by unfold IsTerminalPairing; decide
  have H := (min_tJoin_metric_perfect_matching line lineConnected (fun _ ↦ 0) univ (by decide)).2
    routes hp (by
      refine ⟨⟨_, hp, rfl⟩, ?_⟩
      intro c _; simp [routes, dist0]) (by simp [dist0])
  simpa only [show recoverJoin line routes = {0, 2} by decide] using H.1
