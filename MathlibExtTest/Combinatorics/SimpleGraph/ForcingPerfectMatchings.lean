/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ForcingPerfectMatchings
import Mathlib.Data.Fin.VecNotation

open Finset SimpleGraph SimpleGraph.Subgraph

-- The triangular prism: 012 and 345 are triangles, with rungs 03, 14, 25.
private abbrev prism := SimpleGraph.fromRel (fun x y : Fin 6 =>
  (x < 3 ↔ y < 3) ∨ x.val % 3 = y.val % 3)

-- Row zero is the vertical matching. Row k+1 retains just rung k, with a horizontal
-- edge in each triangle. The convenience table lists mates, not a list of all subgraphs.
private def mate : Fin 4 → Fin 6 → Fin 6 :=
  ![![3, 4, 5, 0, 1, 2], ![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![1, 0, 5, 4, 3, 2]]

private def matching (k : Fin 4) : prism.Subgraph where
  verts := Set.univ
  Adj x y := mate k x = y
  adj_sub := fun {x y} h => (by decide +kernel :
    ∀ k x y, mate k x = y → prism.Adj x y) k x y h
  edge_vert := fun _ => Set.mem_univ _
  symm.symm := fun x y h => (by decide +kernel : ∀ k x y, mate k x = y → mate k y = x) k x y h

private lemma perfect (k) : (matching k).IsPerfectMatching :=
  isPerfectMatching_iff.mpr fun x => ⟨mate k x, rfl, fun _ h => Eq.symm h⟩

private lemma diagonal_card : (matching 0).edgeSet.ncard = 3 := by
  let E : Finset (Sym2 (Fin 6)) := {s(0, 3), s(1, 4), s(2, 5)}
  have eq : (matching 0).edgeSet = E := by
    ext ⟨⟨a, b⟩⟩; exact (by decide +kernel : ∀ a b, mate 0 a = b ↔ s(a, b) ∈ E) a b
  rw [eq, Set.ncard_coe_finset]; decide +kernel

private lemma alternate_ne (i : Fin 3) : matching i.succ ≠ matching 0 := by
  obtain ⟨x, hx⟩ := (by decide +kernel : ∀ i : Fin 3, ∃ x, mate i.succ x ≠ mate 0 x) i
  intro eq; have h : (matching 0).Adj x (mate i.succ x) := eq ▸ (rfl : (matching i.succ).Adj _ _)
  exact hx (Eq.symm h)

-- Any single specified rung survives in another matching; any two force the third.
private lemma vertical : (matching 0).forcingNumber = 2 := by
  have upper := forcingNumber_le_pred (perfect 0); rw [diagonal_card] at upper
  suffices h : ¬(matching 0).forcingNumber ≤ 1 by omega
  rintro low; obtain ⟨S, hs, size⟩ := (forcingNumber_le_iff (perfect 0)).mp low
  by_cases non : S.Nonempty
  · obtain ⟨e, he⟩ := non; obtain ⟨⟨a, b⟩⟩ := e
    obtain ⟨i, hi⟩ := (by decide +kernel : ∀ a b, mate 0 a = b →
      ∃ i : Fin 3, mate i.succ a = b) a b (hs.1 he)
    exact alternate_ne i (hs.2 _ (perfect _) (fun f hf =>
      (card_le_one.mp size f hf _ he).symm ▸ hi))
  · exact alternate_ne 0 (hs.2 _ (perfect _) (fun _ hf => (non ⟨_, hf⟩).elim))

-- On this same graph, specifying the horizontal edge 01 forces 25 and then 34.
private lemma horizontal : (matching 3).forcingNumber = 1 := by
  have forced : (matching 3).IsForcingSet {s(0, 1)} := by
    refine ⟨Set.singleton_subset_iff.mpr (by decide : mate 3 0 = 1), fun N hn keep => ?_⟩
    have e01 : N.Adj 0 1 := keep (Set.mem_singleton _)
    have candidate (a b : Fin 6) (ab : N.Adj a b) {x y : Fin 6} (xy : N.Adj x y) :
        (x = a → y = b) ∧ (x = b → y = a) ∧ (y = a → x = b) ∧ (y = b → x = a) := by
      exact ⟨fun h => hn.1.eq_of_adj_left (h ▸ xy) ab,
        fun h => hn.1.eq_of_adj_left (h ▸ xy) ab.symm,
        fun h => hn.1.eq_of_adj_left (h ▸ xy.symm) ab,
        fun h => hn.1.eq_of_adj_left (h ▸ xy.symm) ab.symm⟩
    obtain ⟨v, hv, _⟩ := isPerfectMatching_iff.mp hn 2
    have eq : v = 5 := (by decide +kernel : ∀ v : Fin 6, prism.Adj 2 v →
      (v = 0 → (2 : Fin 6) = 1) → (v = 1 → (2 : Fin 6) = 0) → v = 5) v hv.adj_sub
      (candidate _ _ e01 hv).2.2.1 (candidate _ _ e01 hv).2.2.2
    subst v
    apply Subgraph.ext (hn.2.verts_eq_univ.trans (perfect 3).2.verts_eq_univ.symm)
    funext x y; apply propext
    have forward {x y : Fin 6} (h : N.Adj x y) : mate 3 x = y := by
      have finiteCheck : ∀ x y : Fin 6, prism.Adj x y →
          ((x = 0 → y = 1) ∧ (x = 1 → y = 0) ∧ (y = 0 → x = 1) ∧ (y = 1 → x = 0)) →
          ((x = 2 → y = 5) ∧ (x = 5 → y = 2) ∧ (y = 2 → x = 5) ∧ (y = 5 → x = 2)) →
          mate 3 x = y := by decide +kernel
      exact finiteCheck x y h.adj_sub (candidate _ _ e01 h) (candidate _ _ hv h)
    refine ⟨forward, fun hy => ?_⟩
    obtain ⟨w, hw, _⟩ := isPerfectMatching_iff.mp hn x
    exact ((forward hw).symm.trans hy) ▸ hw
  have upper := (forcingNumber_le_iff (perfect 3)).mpr
    ⟨{s(0, 1)}, by simpa using forced, card_singleton _ |>.le⟩
  suffices pos : ¬(matching 3).forcingNumber ≤ 0 by omega
  intro h; obtain ⟨S, hs, size⟩ := (forcingNumber_le_iff (perfect 3)).mp h
  have empty := card_eq_zero.mp (by omega : S.card = 0)
  exact (alternate_ne 2).symm (hs.2 _ (perfect 0) (by simp [empty]))

example : (matching 0).forcingNumber = 2 ∧ (matching 3).forcingNumber = 1 := ⟨vertical, horizontal⟩

example : ∀ e ∈ (matching 0).edgeSet, ∀ f ∈ (matching 0).edgeSet, e ≠ f →
    ∃ (u : Fin 6) (p : prism.Walk u u), p.IsCycle ∧
      p.toSubgraph.spanningCoe.IsAlternating (matching 0).spanningCoe ∧
      ∀ x ∈ p.support, x ∈ e ∨ x ∈ f :=
  (forcingNumber_eq_pred_iff (perfect 0) (by rw [diagonal_card]; decide)).mp
    (by rw [vertical, diagonal_card])
