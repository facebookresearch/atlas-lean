/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.MarkingPaging

/-!
# Paging miss-count API

One counting vocabulary across the paging modules: a miss is a request outside
the cache before the step; any online pager whose steps are legal transitions
has a cache-system trace with the same requests and miss count; FIFO has such a
trace from every cache of at most `k` pages; at capacity one every legal trace
from a cache of at most one page has the LRU miss count.

Sources: Sleator and Tarjan 1985 (LRU/FIFO competitiveness); Borodin and
El-Yaniv, *Online Computation and Competitive Analysis*, chapter 3.

Note: `optTrace` is deliberately not part of this API (it disagrees with the
trace semantics at zero capacity; see the test file).

## Cost model

The cost is the number of misses; there is no computation to charge.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.PagingMissAPI

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.MarkingPaging

variable {α : Type*} [DecidableEq α]

/-- A transition's event is a miss exactly when its request misses the cache. -/
theorem isMiss_eq_of_tr {k : ℕ} {before after : List α} {e : CacheEvent α}
    (h : (cacheLTS k).Tr before e after) : e.isMiss = !decide (e.request ∈ before) := by
  cases e with
  | hit r =>
      obtain ⟨hmem, -⟩ := h
      simp [CacheEvent.request, CacheEvent.isMiss, hmem]
  | miss r v =>
      cases v with
      | none =>
          obtain ⟨hmiss, -⟩ := h
          simp [CacheEvent.request, CacheEvent.isMiss, hmiss]
      | some v =>
          obtain ⟨-, hmiss, -, -, -⟩ := h
          simp [CacheEvent.request, CacheEvent.isMiss, hmiss]

/-- Any legal online pager has a cache-system trace matching requests and misses. -/
theorem exists_trace_of_tr {k : ℕ} (A : OnlinePager α k)
    (hstep : ∀ (q : A.State) (p : α), ∃ e : CacheEvent α, e.request = p ∧
      (cacheLTS k).Tr (A.cache q) e (A.cache (A.step q p))) :
    ∀ (q : A.State) (σ : List α), ∃ events : List (CacheEvent α),
      (cacheLTS k).MTr (A.cache q) events (A.cache (σ.foldl A.step q)) ∧
      events.map CacheEvent.request = σ ∧ misses events = A.misses q σ := by
  intro q σ
  induction σ generalizing q with
  | nil => exact ⟨[], .refl, rfl, rfl⟩
  | cons p σ ih =>
      obtain ⟨e, hreq, htr⟩ := hstep q p
      obtain ⟨events, hMTr, hmap, hmiss⟩ := ih (A.step q p)
      refine ⟨e :: events, .stepL htr hMTr, ?_, ?_⟩
      · simp only [List.map_cons, hreq, hmap]
      · simp only [misses, OnlinePager.misses, List.countP_cons] at hmiss ⊢
        rw [hmiss, isMiss_eq_of_tr htr, hreq]
        by_cases hp : p ∈ A.cache q
        · rw [ite_eq_left hp]
          have h0 : (!decide (p ∈ A.cache q)) = false := by simp [hp]
          rw [h0, ite_eq_right (by decide)]
          omega
        · rw [ite_eq_right hp]
          have h1 : (!decide (p ∈ A.cache q)) = true := by simp [hp]
          rw [h1, ite_eq_left rfl]
          omega

/-- Every FIFO step from a cache of at most `k` pages is justified by a cache-system
transition for the request. -/
theorem exists_tr_fifoStep {k : ℕ} {c : List α} (hck : c.length ≤ k) (p : α) :
    ∃ e : CacheEvent α, e.request = p ∧ (cacheLTS k).Tr c e (fifoStep k c p) := by
  by_cases hp : p ∈ c
  · refine ⟨.hit p, rfl, ?_⟩
    simp only [fifoStep, hp, ↓reduceIte]
    exact ⟨hp, List.Perm.refl _⟩
  · by_cases hlt : c.length < k
    · refine ⟨.miss p none, rfl, ?_⟩
      simp only [fifoStep, hp, hlt, ↓reduceIte]
      exact ⟨hp, Or.inr ⟨hlt, List.perm_append_singleton p c⟩⟩
    · by_cases hc : c = []
      · subst hc
        have hk0 : k = 0 := by
          simp only [List.length_nil] at hlt
          omega
        have hstep : fifoStep 0 ([] : List α) p = [] := by simp [fifoStep]
        refine ⟨.miss p none, rfl, ?_⟩
        rw [hk0, hstep]
        exact ⟨hp, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨hd, tl, rfl⟩ := List.exists_cons_of_ne_nil hc
        have hfull : (hd :: tl).length = k := by omega
        have hlen1 : (hd :: tl).length = tl.length + 1 := rfl
        have hkpos : 0 < k := by omega
        refine ⟨.miss p (some hd), rfl, ?_⟩
        simp only [fifoStep, hp, hlt, ↓reduceIte]
        refine ⟨hkpos, hp, hfull, List.mem_cons_self, ?_⟩
        rw [List.erase_cons_head]
        exact List.perm_append_singleton p tl

/-- From a cache of at most `k` pages, FIFO has a cache-system trace with the same
requests and miss count. -/
theorem exists_trace_fifoStep {k : ℕ} {c : List α} (hck : c.length ≤ k) (σ : List α) :
    ∃ events : List (CacheEvent α), (cacheLTS k).MTr c events (σ.foldl (fifoStep k) c) ∧
      events.map CacheEvent.request = σ ∧ misses events = policyMisses (fifoStep k) c σ := by
  induction σ generalizing c with
  | nil => exact ⟨[], .refl, rfl, rfl⟩
  | cons p σ ih =>
      obtain ⟨e, hreq, htr⟩ := exists_tr_fifoStep hck p
      have hck' : (fifoStep k c p).length ≤ k := by
        unfold fifoStep
        split_ifs
        · exact hck
        · simp; omega
        · simp; omega
      obtain ⟨events, hMTr, hmap, hmiss⟩ := ih hck'
      refine ⟨e :: events, .stepL htr hMTr, ?_, ?_⟩
      · simp only [List.map_cons, hreq, hmap]
      · simp only [misses, policyMisses, List.countP_cons] at hmiss ⊢
        rw [hmiss, isMiss_eq_of_tr htr, hreq]
        by_cases hp : p ∈ c
        · rw [ite_eq_left hp]
          have h0 : (!decide (p ∈ c)) = false := by simp [hp]
          rw [h0, ite_eq_right (by decide)]
          omega
        · rw [ite_eq_right hp]
          have h1 : (!decide (p ∈ c)) = true := by simp [hp]
          rw [h1, ite_eq_left rfl]
          omega

/-- At capacity one, every legal trace from a cache of at most one page has the LRU miss count. -/
theorem misses_eq_lruMisses_one {c c' : List α} {events : List (CacheEvent α)}
    (h : (cacheLTS 1).MTr c events c') (hck : c.length ≤ 1) :
    misses events = lruMisses 1 c (events.map CacheEvent.request) := by
  induction h with
  | refl => rfl
  | @stepL s1 e s2 es s3 htr _ ih =>
      have h2 : s2.length ≤ 1 := by
        cases e with
        | hit r =>
            obtain ⟨-, hperm⟩ := htr
            rw [hperm.length_eq]
            exact hck
        | miss r v =>
            cases v with
            | none =>
                obtain ⟨-, hzero | hspare⟩ := htr
                · obtain ⟨h10, -, -⟩ := hzero
                  omega
                · obtain ⟨hspace, hperm⟩ := hspare
                  rw [hperm.length_eq, List.length_cons]
                  omega
            | some v =>
                obtain ⟨-, -, hfull, hvmem, hperm⟩ := htr
                rw [hperm.length_eq, List.length_cons, List.length_erase_of_mem hvmem]
                omega
      have ih' := ih h2
      have hforce : s2 = lruStep 1 s1 e.request := by
        have singleton : ∀ (l : List α) (r : α), l.length ≤ 1 → r ∈ l → l = [r] := by
          intro l r hl hmem
          cases l with
          | nil => simp at hmem
          | cons x xs =>
              cases xs with
              | nil =>
                  simp only [List.mem_singleton] at hmem
                  subst hmem
                  rfl
              | cons y ys =>
                  simp only [List.length_cons] at hl
                  omega
        cases e with
        | hit r =>
            obtain ⟨hmem, hperm⟩ := htr
            have hs1 : s1 = [r] := singleton s1 r hck hmem
            have hs2 : s2 = [r] := singleton s2 r h2 (hperm.mem_iff.mpr hmem)
            rw [hs2, hs1]
            change [r] = lruStep 1 [r] r
            rw [lruStep, List.erase_cons_head]
            rfl
        | miss r v =>
            cases v with
            | none =>
                obtain ⟨-, hzero | hspare⟩ := htr
                · obtain ⟨h10, -, -⟩ := hzero
                  omega
                · obtain ⟨hspace, hperm⟩ := hspare
                  have hempty : s1 = [] := List.length_eq_zero_iff.mp (by omega)
                  rw [hempty] at hperm
                  have hs2 : s2 = [r] := singleton s2 r h2
                    (hperm.mem_iff.mpr List.mem_cons_self)
                  rw [hs2, hempty]
                  change [r] = lruStep 1 [] r
                  rfl
            | some v =>
                obtain ⟨-, hmiss, hfull, hvmem, hperm⟩ := htr
                have hs1 : s1 = [v] := singleton s1 v hck hvmem
                rw [hs1, List.erase_cons_head] at hperm
                have hs2 : s2 = [r] := singleton s2 r h2
                  (hperm.mem_iff.mpr List.mem_cons_self)
                have hmiss' : r ∉ [v] := hs1 ▸ hmiss
                rw [hs2, hs1]
                change [r] = lruStep 1 [v] r
                rw [lruStep, List.erase_of_not_mem hmiss']
                rfl
      rw [hforce] at ih'
      simp only [List.map_cons, misses, lruMisses, List.countP_cons] at ih' ⊢
      rw [ih', isMiss_eq_of_tr htr]
      by_cases hp : e.request ∈ s1
      · rw [ite_eq_left hp]
        have h0 : (!decide (e.request ∈ s1)) = false := by simp [hp]
        rw [h0, ite_eq_right (by decide)]
        omega
      · rw [ite_eq_right hp]
        have h1 : (!decide (e.request ∈ s1)) = true := by simp [hp]
        rw [h1, ite_eq_left rfl]
        omega

end Cslib.Algorithms.Lean.Online.PagingMissAPI
