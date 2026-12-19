/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConfigurationModel.TwoRegularPartition
import Mathlib.Tactic.NormNum

/-! # The 105 labeled pairings at four degree-two vertices -/

noncomputable section
open Finset
open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted
open MathlibExt.Probability.ConfigurationModel.TwoRegularPartition
namespace MathlibExtTest.TwoRegularPartition

private abbrev H (n : ℕ) := HalfEdge (fun _ : Fin n ↦ 2)
private abbrev M (n : ℕ) := Matching (fun _ : Fin n ↦ 2)
private abbrev Simple {n} (f : M n) :=
  WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.IsSimple f

-- Insertion histories enumerate the actual matchings bijectively. The tag's first
-- coordinate tells us which old component, if any, is joined by the new vertex.
@[reducible] private def Code : ℕ → Type
  | 0 => Unit
  | n + 1 => Code n × Option (H n)
private instance codeFinite : (n : ℕ) → Fintype (Code n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := codeFinite n; inferInstanceAs (Fintype (Code n × Option (H n)))
private def empty : M 0 := ⟨Equiv.refl _, fun a ↦ Fin.elim0 a.1⟩
private def encode : (n : ℕ) → Code n ≃ M n
  | 0 => ⟨fun _ ↦ empty, fun _ ↦ (), fun _ ↦ rfl,
      fun _ ↦ Subtype.ext (Equiv.ext (fun a ↦ Fin.elim0 a.1))⟩
  | n + 1 => ((encode n).prodCongr (Equiv.refl _)).trans (insertEquiv n)
private def key : {n : ℕ} → Code n → Fin n → ℕ
  | 0, _, i => Fin.elim0 i
  | n + 1, (t, c), i => Fin.lastCases (c.elim n (fun h ↦ key t h.1)) (key t) i
private lemma key_lt {n} (t : Code n) (i : Fin n) : key t i < n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨t, c⟩ := t; induction i using Fin.lastCases with
    | last => cases c <;> simp only [key, Fin.lastCases_last, Option.elim_none, Option.elim_some]
              · omega
              · exact (ih _ _).trans (Nat.lt_succ_self n)
    | cast i => simpa [key] using (ih t i).trans (Nat.lt_succ_self n)
private lemma key_iff {n} (t : Code n) (i j : Fin n) :
    (graph (encode n t)).Reachable i j ↔ key t i = key t j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨t, c⟩ := t; have ⟨old, last⟩ := insert_reachable (encode n t) c
    change (graph (insertEquiv n (encode n t, c))).Reachable i j ↔ _
    have l (j : Fin n) : (graph (insertEquiv n (encode n t, c))).Reachable (Fin.last n) j.castSucc ↔
        key (n := n+1) (t, c) (Fin.last n) = key (n := n+1) (t, c) j.castSucc := by
      rw [last]; cases c <;> simp [key, ih, Ne.symm (key_lt t j).ne]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => exact l j
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (SimpleGraph.reachable_comm).trans ((l i).trans eq_comm)
      | cast j => rw [old, ih]; simp [key]
private def size {n} (t : Code n) (i : Fin n) := (univ.filter fun j ↦ key t j = key t i).card
private lemma represents {n} (t : Code n) (i : Fin n) :
    ((partition (encode n t)).part i).card = size t i := by
  unfold size; congr 1; ext j; rw [mem_component, key_iff]; simp [eq_comm]

-- The sum of squared block sizes distinguishes all five shapes at n = 4:
-- 1+1+1+1, 2+1+1, 2+2, 3+1, and 4 give respectively 4, 6, 8, 10, and 16.
private def shape (f : M 4) := ∑ i, ((partition f).part i).card
private def tally (s : ℕ) := (univ.filter fun t : Code 4 ↦ (∑ i, size t i) = s).card
private lemma tally_eq (s : ℕ) : (univ.filter fun f : M 4 ↦ shape f = s).card = tally s := by
  rw [card_filter, ← Equiv.sum_comp (encode 4)]; unfold shape tally; rw [card_filter]
  apply sum_congr rfl; intro t _
  have h := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun i _ ↦ represents t i)
  split_ifs <;> simp_all
example : Fintype.card (M 4) = 105 ∧
    (univ.filter fun f : M 4 ↦ shape f = 4).card = 1 ∧
    (univ.filter fun f : M 4 ↦ shape f = 6).card = 12 ∧
    (univ.filter fun f : M 4 ↦ shape f = 8).card = 12 ∧
    (univ.filter fun f : M 4 ↦ shape f = 10).card = 32 ∧
    (univ.filter fun f : M 4 ↦ shape f = 16).card = 48 := by
  rw [← Fintype.card_congr (encode 4)]; simp_rw [tally_eq]; decide +kernel
private def sizes (s : ℕ) := (univ.filter fun t : Code 4 ↦ size t 0 = s).card
private lemma sizes_eq (s : ℕ) : (univ.filter fun f : M 4 ↦ ((partition f).part 0).card = s).card =
    sizes s := by
  rw [card_filter, ← Equiv.sum_comp (encode 4), sizes, card_filter]; apply sum_congr rfl; intro t _
  rw [represents]
example : (univ.filter fun f : M 4 ↦ ((partition f).part 0).card = 1).card = 15 ∧
    (univ.filter fun f : M 4 ↦ ((partition f).part 0).card = 2).card = 18 ∧
    (univ.filter fun f : M 4 ↦ ((partition f).part 0).card = 3).card = 24 ∧
    (univ.filter fun f : M 4 ↦ ((partition f).part 0).card = 4).card = 48 := by
  simp_rw [sizes_eq]; decide +kernel
example : (∑ f : M 4, (((partition f).part 0).card : ℝ)) / Fintype.card (M 4) = 3 := by
  exact (rooted_mean (n := 4) 0).trans (by norm_num)
private lemma simple_test (t : Code 4) : Simple (encode 4 t) ↔ ∀ i, 3 ≤ size t i := by
  unfold Simple; rw [simple_iff]; constructor
  · intro h i; rw [← represents]; exact h _ ((partition _).part_mem.mpr (mem_univ _))
  · intro h B hb; obtain ⟨i, hi⟩ := (partition _).nonempty_of_mem_parts hb
    rw [← (partition _).part_eq_of_mem hb hi, represents]; exact h i
open scoped Classical in
example : (univ.filter fun f : M 4 ↦ Simple f).card = 48 ∧ connectedProb 4 = 16 / 35 := by
  constructor
  · rw [card_filter, ← Equiv.sum_comp (encode 4)]
    have eq (t : Code 4) : (if Simple (encode 4 t) then 1 else 0) =
        (if ∀ i, 3 ≤ size t i then 1 else 0) := by
      have h := simple_test t; split_ifs <;> tauto
    change (∑ t : Code 4, if Simple (encode 4 t) then 1 else 0) = 48
    simp_rw [eq]; decide +kernel
  · rw [(connected_exact 4 (by decide)).1]; norm_num [prod_range_succ, Nat.factorial]

-- At this size a simple pairing cannot split into components of size at least three.
open scoped Classical in
example : (univ.filter fun f : M 4 ↦ Simple f ∧ ¬ (graph f).Connected).card = 0 := by
  rw [card_filter, ← Equiv.sum_comp (encode 4)]
  have conn (t : Code 4) : (graph (encode 4 t)).Connected ↔ ∀ i, key t 0 = key t i := by
    constructor
    · intro h i; exact (key_iff t 0 i).mp (h 0 i)
    · intro h; exact (graph _).connected_iff_exists_forall_reachable.mpr
        ⟨0, fun i ↦ (key_iff t 0 i).mpr (h i)⟩
  change (∑ t : Code 4, if Simple (encode 4 t) ∧ ¬ (graph (encode 4 t)).Connected then 1 else 0) = 0
  have eq (t : Code 4) : (if Simple (encode 4 t) ∧ ¬ (graph (encode 4 t)).Connected then 1 else 0) =
      (if (∀ i, 3 ≤ size t i) ∧ ¬ (∀ i, key t 0 = key t i) then 1 else 0) := by
    have a := simple_test t; have b := conn t; split_ifs <;> tauto
  simp_rw [eq]; decide +kernel

-- With no vertices the unique partition is top, but there is no connected graph.
open scoped Classical in
example : connectedProb 0 = 0 ∧ ∀ f : M 0, partition f = ⊤ := by
  constructor
  · have no (f : M 0) : ¬(graph f).Connected := fun h ↦ Fin.elim0 (Classical.choice h.nonempty)
    simp [connectedProb, no]
  · intro f
    ext B
    constructor <;> intro h
    · obtain ⟨i, _⟩ := (partition f).nonempty_of_mem_parts h
      exact Fin.elim0 i
    · obtain ⟨i, _⟩ := (⊤ : Finpartition (univ : Finset (Fin 0))).nonempty_of_mem_parts h
      exact Fin.elim0 i

-- At two vertices the event of simplicity is empty, so one cannot condition on it.
open scoped Classical in
example : (univ.filter fun f : M 2 ↦ Simple f).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  have lower := (simple_iff f).mp (mem_filter.mp hf).2 _
    ((partition f).part_mem.mpr (mem_univ (0 : Fin 2)))
  have upper := card_le_univ ((partition f).part (0 : Fin 2))
  simp only [Fintype.card_fin] at upper
  omega

end MathlibExtTest.TwoRegularPartition
