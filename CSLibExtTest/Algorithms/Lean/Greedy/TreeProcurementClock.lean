/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.TreeProcurementClock
import Mathlib.Tactic

/-! # Distinct purchases at the opening and at a rival's dropout

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–272 and Exercise 15.4, p. 285. The triangle-plus-bridge, tie priorities, replacement report and graph-prefix checks below are examples proved here.
-/

open Finset Function SimpleGraph Cslib.Algorithms.Lean.TreeProcurement

-- Edges 0,1,2 form a triangle; edge 3 is the pendant bridge. Every tree needs edge 3
-- and exactly two of the other three. Withdrawals of already purchased edges do nothing.
private def family : Finset (Finset (Fin 4)) := {{0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
private def bids : Fin 4 → ℝ := ![9, 5, 2, 3]
private def order : List (Fin 4) := [0, 1, 3, 2]

private lemma survivor {E : Type*} [DecidableEq E] (A : Finset E) (xs : List E) :
    purchase {A} xs = A := by
  induction xs with
  | nil =>
    have sel := (singleton_nonempty A).choose_spec
    simpa only [purchase, dite_eq_left (singleton_nonempty A), mem_singleton] using sel
  | cons x xs ih =>
    have st : withdraw {A} x = {A} := by by_cases h : x ∈ A <;> simp [withdraw, h]
    rw [purchase, st, ih]

private lemma first : withdraw family 0 = {{1, 2, 3}} := by decide
private lemma second : withdraw family 1 = {{0, 2, 3}} := by decide
private lemma bridge : ∀ T ∈ family, (3 : Fin 4) ∈ T := by decide
private lemma avoid0 : ¬ ∀ T ∈ family, (0 : Fin 4) ∈ T := by decide
private lemma avoid1 : ¬ ∀ T ∈ family, (1 : Fin 4) ∈ T := by decide
private lemma avoid2 : ¬ ∀ T ∈ family, (2 : Fin 4) ∈ T := by decide

example : purchase family order = {1, 2, 3} ∧ quote bids 3 family 12 order = 12 ∧
    quote bids 1 family 12 order = 9 ∧ quote bids 2 family 12 order = 9 ∧
    utility family 12 bids order 0 9 = 0 := by
  have w : purchase family order = {1, 2, 3} := by rw [order, purchase, first, survivor]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [order, quote, ite_eq_left bridge]
  · rw [order, quote, ite_eq_right avoid1, first, quote, ite_eq_left (by decide)]; rfl
  · rw [order, quote, ite_eq_right avoid2, first, quote, ite_eq_left (by decide)]; rfl
  · rw [utility, w, ite_eq_right (by decide)]

-- Both tied cost-nine edges would like to avoid dropping first; their truthful utility
-- at the boundary is zero, whether bought or not. Do not delete all tied edges at once.
example : let b := update bids 1 9
    purchase family [0, 1, 3, 2] = {1, 2, 3} ∧ purchase family [1, 0, 3, 2] = {0, 2, 3} ∧
    quote b 1 family 12 [0, 1, 3, 2] = 9 ∧ quote b 0 family 12 [1, 0, 3, 2] = 9 := by
  intro b; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [purchase, first, survivor]
  · rw [purchase, second, survivor]
  · rw [quote, ite_eq_right avoid1, first, quote, ite_eq_left (by decide)]; simp [b, bids]
  · rw [quote, ite_eq_right avoid0, second, quote, ite_eq_left (by decide)]; simp [b]

-- A report above the threshold eliminates the originally purchased bidder. The list of
-- withdrawals really changes; true cost remains five in both utility evaluations.
example : utility family 12 bids order 1 5 = 4 ∧
    utility family 12 (update bids 1 10) [1, 0, 3, 2] 1 5 = 0 := by
  constructor
  · rw [utility, order, purchase, first, survivor, ite_eq_left (by decide), quote,
      ite_eq_right avoid1, first, quote, ite_eq_left (by decide)]; norm_num [bids]
  · rw [utility, purchase, second, survivor, ite_eq_right (by decide)]

-- The triangle deletions used in the graph-prefix result are graph deletions, not a
-- chosen cost oracle. A single deletion from the complete triangle keeps it connected.
example : ∃ B ∈ trees (⊤ : SimpleGraph (Fin 3)), s((0 : Fin 3), 1) ∉ B := by
  apply (deletion_connected connected_top _).mp
  rw [connected_iff]; refine ⟨?_, inferInstance⟩
  intro i j
  have left (x : Fin 3) : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Reachable x 2 := by
    fin_cases x
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.rfl
  exact (left i).trans (left j).symm

-- With two separate replacement pairs, the first deletion does not force every eventual
-- winner. Edge 1 is paid nine after edge 0 drops; edge 3 is bought only later, at seven.
private def pairs : Finset (Finset (Fin 4)) := {{0, 2}, {1, 2}, {0, 3}, {1, 3}}
private def costs : Fin 4 → ℝ := ![9, 4, 7, 2]

example : let xs : List (Fin 4) := [0, 2, 1, 3]
    purchase pairs xs = {1, 3} ∧ quote costs 1 pairs 10 xs = 9 ∧ quote costs 3 pairs 10 xs = 7 := by
  intro xs; have s : withdraw pairs 0 = {{1, 2}, {1, 3}} := by decide
  have t : withdraw ({{1, 2}, {1, 3}} : Finset (Finset (Fin 4))) 2 = {{1, 3}} := by decide
  dsimp only [xs]; refine ⟨?_, ?_, ?_⟩
  · rw [purchase, s, purchase, t, survivor]
  · rw [quote, ite_eq_right (by decide), s, quote, ite_eq_left (by decide)]; rfl
  · rw [quote, ite_eq_right (by decide), s, quote, ite_eq_right (by decide), t, quote,
      ite_eq_left (by decide)]; rfl

-- With cost eight, staying until the second replacement (price seven) buys at a loss;
-- quitting after the first event, before the second one, is strictly better.
example : let ev : List (ℝ × Fin 4) := [(9, 0), (7, 2)]
    stoppingUtility 3 8 (fun _ p => decide (8 ≤ p)) [] pairs 10 ev = 0 ∧
    stoppingUtility 3 8 (fun _ _ => true) [] pairs 10 ev = -1 := by
  intro ev; have s : withdraw pairs 0 = {{1, 2}, {1, 3}} := by decide
  have t : withdraw ({{1, 2}, {1, 3}} : Finset (Finset (Fin 4))) 2 = {{1, 3}} := by decide
  have nf : ¬∀ T ∈ pairs, (3 : Fin 4) ∈ T := by decide
  have mid : ¬∀ T ∈ ({{1, 2}, {1, 3}} : Finset (Finset (Fin 4))), (3 : Fin 4) ∈ T := by decide
  norm_num [ev, stoppingUtility, s, t, ite_eq_right nf, ite_eq_right mid]

-- In a two-vertex connected simple graph the only edge cannot drop out: its deletion is
-- disconnected, so every completion contains it before the clock has moved.
example : ∀ B ∈ trees (⊤ : SimpleGraph Bool), s(false, true) ∈ B := by
  have eq : (⊤ : SimpleGraph Bool).deleteEdges {s(false, true)} = ⊥ := by
    ext a b; cases a <;> cases b <;> decide
  intro B hb; by_contra no
  have conn := (deletion_connected connected_top s(false, true)).mpr ⟨B, hb, no⟩
  rw [eq, connected_bot_iff] at conn
  exact Bool.false_ne_true (conn.1.allEq false true)
