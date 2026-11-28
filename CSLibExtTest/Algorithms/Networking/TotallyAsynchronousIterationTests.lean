/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.TotallyAsynchronousIteration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the totally asynchronous iteration model

In a two-node example, node 0 starts computing at times 1, 7, … and sends at 3, 9, …;
node 1 computes at 3, 9, … and sends at 1, 7, …. Both nodes receive while computing.
One computation must use the old remote estimate, and one transmission must use a local
estimate just committed at its start. We also check a missing link and an unscheduled write.
-/

namespace Cslib.Algorithms.Networking.AsynchronousIteration.Tests

open Set
open scoped NNReal

private def periodic (a b : ℕ) : Set (ℝ≥0 × ℝ≥0) :=
  {p | ∃ k : ℕ, p = (↑(6 * k + a : ℕ), ↑(6 * k + b : ℕ))}

private def writes (j m : Fin 2) : Set (ℝ≥0 × ℝ≥0) :=
  if j = m then (if j = 0 then periodic 1 3 else periodic 3 5)
  else (if m = 0 then periodic 3 4 else periodic 1 2)

private noncomputable def trace (t : ℝ≥0) (j i : Fin 2) : EReal :=
  if j = 0 then
    (if i = 0 then (if 9 ≤ t then ⊤ else ⊥) else (if 2 ≤ t then ⊤ else ⊥))
  else (if i = 0 then (if 4 ≤ t ∧ t < 10 then ⊥ else ⊤) else ⊤)

private noncomputable def update : (↑(univ : Set (Fin 2 → EReal))) → ↑(univ : Set (Fin 2 → EReal)) :=
  fun v ↦ ⟨fun i ↦ if i = 0 then v.val 1 else ⊤, mem_univ _⟩

private theorem periodic_pos {a b : ℕ} (hab : a < b) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ periodic a b) : p.1 < p.2 := by
  obtain ⟨k, rfl⟩ := hp
  change (↑(6 * k + a : ℕ) : ℝ≥0) < ↑(6 * k + b : ℕ)
  exact_mod_cast Nat.add_lt_add_left hab (6 * k)

private theorem separated {a b c d k l : ℕ} (hbc : b ≤ 6 + c) (hda : d ≤ 6 + a)
    (hsame : k = l → b ≤ c ∨ d ≤ a) :
    (↑(6 * k + b : ℕ) : ℝ≥0) ≤ ↑(6 * l + c : ℕ) ∨
      (↑(6 * l + d : ℕ) : ℝ≥0) ≤ ↑(6 * k + a : ℕ) := by
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · left
    exact_mod_cast (show 6 * k + b ≤ 6 * l + c by omega)
  · rcases hsame rfl with h | h
    · left
      exact_mod_cast Nat.add_le_add_left h (6 * k)
    · right
      exact_mod_cast Nat.add_le_add_left h (6 * k)
  · right
    exact_mod_cast (show 6 * l + d ≤ 6 * k + a by omega)

private theorem periodic_pairwise {a b : ℕ} (hba : b ≤ 6 + a) :
    (periodic a b).Pairwise fun p q ↦ p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  rintro p ⟨k, rfl⟩ q ⟨l, rfl⟩ hne
  exact separated hba hba fun h ↦ (hne (h ▸ rfl)).elim

private theorem cutoff_iff {S : Set (ℝ≥0 × ℝ≥0)} {s t u v : ℝ≥0} (hst : s ≤ t)
    (h : Disjoint (Ioc s t) (Prod.snd '' S)) (huv : (u, v) ∈ S) : v ≤ t ↔ v ≤ s := by
  refine ⟨fun ht ↦ le_of_not_gt fun hs ↦ ?_, fun hs ↦ hs.trans hst⟩
  exact Set.disjoint_left.mp h ⟨hs, ht⟩ (mem_image_of_mem Prod.snd huv)

private theorem validTrace : IsTotallyAsynchronousRun id univ update trace writes := by
  apply isTotallyAsynchronousRun_iff.mpr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j m p hp
    fin_cases j <;> fin_cases m <;> exact periodic_pos (by decide) hp
  · intro j m
    fin_cases j <;> fin_cases m <;> exact periodic_pairwise (by decide)
  · intro j m h p hp q hq
    fin_cases j <;> fin_cases m
    · exact (h rfl).elim
    · obtain ⟨k, rfl⟩ := hp
      obtain ⟨l, rfl⟩ := hq
      exact separated (by decide) (by decide) (fun _ ↦ Or.inl (by decide))
    · obtain ⟨k, rfl⟩ := hp
      obtain ⟨l, rfl⟩ := hq
      exact separated (by decide) (by decide) (fun _ ↦ Or.inr (by decide))
    · exact (h rfl).elim
  · intro j s t h
    refine ⟨mem_univ _, fun i hi ↦ ?_⟩
    change i = j at hi
    subst i
    fin_cases j
    · obtain ⟨k, hk⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      have hcut : 9 ≤ (↑(6 * k + 3 : ℕ) : ℝ≥0) ↔ 2 ≤ (↑(6 * k + 1 : ℕ) : ℝ≥0) := by
        norm_cast
        omega
      push_cast at hcut
      simp [trace, update, hcut]
    · simp [trace, update]
  · intro j m s t hne h i hi
    change i = m at hi
    subst i
    fin_cases j <;> fin_cases m
    · exact (hne rfl).elim
    · obtain ⟨k, hk⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      simp [trace]
    · obtain ⟨k, hk⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      have hcut : (↑(6 * k + 4 : ℕ) : ℝ≥0) < 10 ↔ ¬ (9 : ℝ≥0) ≤ ↑(6 * k + 3 : ℕ) := by
        norm_cast
        omega
      push_cast at hcut
      by_cases hk' : (9 : ℝ≥0) ≤ 6 * (k : ℝ≥0) + 3 <;> simp [trace, hcut, hk']
    · exact (hne rfl).elim
  · intro j i s t hst h
    fin_cases j <;> fin_cases i
    · have h9 := cutoff_iff hst h (show (7, 9) ∈ writes 0 0 from ⟨1, by norm_num⟩)
      simp [trace, h9]
    · have h2 := cutoff_iff hst h (show (1, 2) ∈ writes 0 1 from ⟨0, by norm_num⟩)
      simp [trace, h2]
    · have h4 := cutoff_iff hst h (show (3, 4) ∈ writes 1 0 from ⟨0, by norm_num⟩)
      have h10 := cutoff_iff hst h (show (9, 10) ∈ writes 1 0 from ⟨1, by norm_num⟩)
      simp [trace, h4, ← not_le, h10]
    · simp [trace]
  · intro m a
    obtain ⟨k, hk⟩ := exists_nat_gt a
    have hstart (c : ℕ) : a ≤ ↑(6 * k + c : ℕ) :=
      hk.le.trans (by exact_mod_cast (show k ≤ 6 * k + c by omega))
    have hend {d : ℕ} (hd : d ≤ 5) : (↑(6 * k + d : ℕ) : ℝ≥0) ≤ ↑(6 * k + 5 : ℕ) := by
      exact_mod_cast Nat.add_le_add_left hd (6 * k)
    refine ⟨↑(6 * k + 5 : ℕ), hk.trans_le ?_, fun j ↦ ?_⟩
    · exact_mod_cast (show k ≤ 6 * k + 5 by omega)
    · fin_cases j <;> fin_cases m
      · exact ⟨_, ⟨k, rfl⟩, hstart 1, hend (by decide : 3 ≤ 5)⟩
      · exact ⟨_, ⟨k, rfl⟩, hstart 1, hend (by decide : 2 ≤ 5)⟩
      · exact ⟨_, ⟨k, rfl⟩, hstart 3, hend (by decide : 4 ≤ 5)⟩
      · exact ⟨_, ⟨k, rfl⟩, hstart 3, hend (by decide : 5 ≤ 5)⟩

-- Independent values: the message arriving at time 2 changes the input, but the
-- computation finishing at 3 still uses the input from time 1.
example : trace 1 0 1 = ⊥ ∧ trace 2 0 1 = ⊤ ∧ trace 3 0 0 = ⊥ ∧ trace 9 0 0 = ⊤ := by
  norm_num [trace]

-- The remote estimate is stale at time 9. The send starting at 9 reads the new
-- value at that endpoint and does not install it remotely until time 10.
example : trace 9 1 0 = ⊥ ∧ trace 9 0 0 = ⊤ ∧ trace 10 1 0 = ⊤ := by
  norm_num [trace]

-- No-dropout requires activity on every link, not just perpetual local computation.
example : ¬ IsTotallyAsynchronousRun id univ update trace
    (fun j m ↦ if j = 1 ∧ m = 0 then ∅ else writes j m) := by
  intro h
  obtain ⟨t, ht, _⟩ := h.update_times_unbounded 1 0 0
  simp at ht

-- Moving the change at time 2 earlier would write a remote buffer without any arrival.
example : ¬ IsTotallyAsynchronousRun id univ update
    (fun t j i ↦ if t = 1 ∧ j = 0 ∧ i = 1 then ⊤ else trace t j i) writes := by
  intro h
  obtain ⟨_, _, _, _, _, hstable, _⟩ := isTotallyAsynchronousRun_iff.mp h
  have hgap : Disjoint (Ioc (0 : ℝ≥0) 1) (Prod.snd '' writes 0 1) := by
    rw [Set.disjoint_left]
    rintro _ hu ⟨p, ⟨k, rfl⟩, rfl⟩
    have hnot : ¬ (↑(6 * k + 2 : ℕ) : ℝ≥0) ≤ 1 := by
      exact_mod_cast (show ¬ 6 * k + 2 ≤ 1 by omega)
    exact hnot hu.2
  have heq := hstable 0 1 0 1 (by norm_num) hgap
  norm_num [trace] at heq

-- A different mapping cannot declare the first computation's output to be the new remote
-- estimate. The computation takes its snapshot at time 1, not at time 3.
example : ¬ IsTotallyAsynchronousRun id univ
    (fun _ ↦ ⟨fun _ ↦ (⊤ : EReal), mem_univ _⟩) trace writes := by
  intro h
  obtain ⟨_, _, _, hcompute, _, _, _⟩ := isTotallyAsynchronousRun_iff.mp h
  obtain ⟨_, heq⟩ := hcompute 0 1 3 (show (1, 3) ∈ writes 0 0 from ⟨0, by norm_num⟩)
  have hbad := heq 0 rfl
  norm_num [trace] at hbad

-- A receiver cannot keep its initial value when a completed transmission delivers another.
example : ¬ IsTotallyAsynchronousRun id univ update
    (fun t j i ↦ if j = 1 ∧ i = 0 then ⊤ else trace t j i) writes := by
  intro h
  obtain ⟨_, _, _, _, hreceive, _, _⟩ := isTotallyAsynchronousRun_iff.mp h
  have hbad := hreceive 1 0 3 4 (by decide) (show (3, 4) ∈ writes 1 0 from ⟨0, by norm_num⟩) 0 rfl
  norm_num [trace] at hbad

-- A direct cutoff calculation for the periodic link: all arrivals at or after 10
-- sample at or after 9.
example : ∀ p ∈ writes 1 0, 10 ≤ p.2 → 9 ≤ p.1 := by
  rintro _ ⟨k, rfl⟩ hk
  simp only at hk ⊢
  norm_cast at hk ⊢
  omega

-- Client: there is exactly one sample for the arrival at 10.
example : ∃! s, (s, 10) ∈ writes 1 0 :=
  validTrace.existsUnique_input_time (mem_image_of_mem Prod.snd (show (9, 10) ∈ writes 1 0 from
    ⟨1, by norm_num⟩))

end Cslib.Algorithms.Networking.AsynchronousIteration.Tests
