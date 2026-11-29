/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.PagingMissAPI

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.PagingMissAPITests

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.MarkingPaging
  Cslib.Algorithms.Lean.Online.PagingMissAPI

variable {α : Type*} [DecidableEq α]

#check isMiss_eq_of_tr
#check exists_trace_of_tr
#check exists_tr_fifoStep
#check exists_trace_fifoStep
#check misses_eq_lruMisses_one

example {k : ℕ} (q : (lruPager α k).State) (hnd : q.1.Nodup) (σ : List α) :
    (lruPager α k).misses q σ = misses (lruTrace k q.1 σ) :=
  (lruPager_misses q σ).trans (lruTrace_spec q.1 σ hnd q.2).2.2.symm

example {k : ℕ} {c : List α} (hnd : c.Nodup) (hck : c.length ≤ k) (σ : List α) :
    policyMisses (lruStep k) c σ = misses (lruTrace k c σ) := by
  rw [policyMisses_lruStep]; exact (lruTrace_spec c σ hnd hck).2.2.symm

example (R : EvictionRule α) {k : ℕ} (s : MarkState α k) (σ : List α) :
    (markingPager R k).misses s σ = misses (markTrace R s σ) :=
  (markTrace_spec R s σ).2.2.symm

example {k : ℕ} (q : (fifoPager α k).State) (σ : List α) :
    ∃ events : List (CacheEvent α), (cacheLTS k).MTr q.1 events (σ.foldl (fifoStep k) q.1) ∧
      events.map CacheEvent.request = σ ∧ misses events = (fifoPager α k).misses q σ := by
  obtain ⟨events, h1, h2, h3⟩ := exists_trace_fifoStep q.2.1 q.2.2 σ
  exact ⟨events, h1, h2, h3.trans (fifoPager_misses q σ).symm⟩

example (k : ℕ) (step : List ℕ → ℕ → List ℕ) (c : List ℕ) (R : EvictionRule ℕ)
    (s : MarkState ℕ k) (A : OnlinePager ℕ k) (q : A.State) :
    policyMisses step c [] = 0 ∧ A.misses q [] = 0 ∧ misses (markTrace R s []) = 0 ∧
      misses (lruTrace k c []) = 0 ∧ lruMisses k c [] = 0 ∧
      misses (furthestInFuture k [] c).1 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by rw [furthestInFuture_nil]; rfl⟩

example : lruMisses 1 ([] : List ℕ) [1, 1, 2, 1, 2, 2] = 4 := by decide
example : policyMisses (fifoStep 1) ([] : List ℕ) [1, 1, 2, 1, 2, 2] = 4 := by decide
example : (fifoPager ℕ 1).misses (fifoPager ℕ 1).init [1, 1, 2, 1, 2, 2] = 4 := by decide
example : (markingPager EvictionRule.last 1).misses (markingPager EvictionRule.last 1).init
    [1, 1, 2, 1, 2, 2] = 4 := by decide
example : lruTrace 1 ([] : List ℕ) [1, 1, 2, 1, 2, 2] =
    [.miss 1 none, .hit 1, .miss 2 (some 1), .miss 1 (some 2), .miss 2 (some 1), .hit 2] := rfl

example (σ c : List ℕ) (hnd : c.Nodup) (hck : c.length ≤ 1) :
    misses (furthestInFuture 1 σ c).1 = lruMisses 1 c σ := by
  obtain ⟨h, -, -⟩ := furthestInFuture_legal 1 σ c hnd hck
  have := misses_eq_lruMisses_one h hck
  rwa [furthestInFuture_requests 1 σ c hnd hck] at this

example : lruTrace 0 ([] : List ℕ) [1, 1] = [.miss 1 none, .miss 1 none] := rfl
example : policyMisses (fifoStep 0) ([] : List ℕ) [1, 1] = 2 := by decide
example : misses (furthestInFuture 0 [1, 1] ([] : List ℕ)).1 = 2 := by
  rw [furthestInFuture_zero_capacity]; decide
-- at zero capacity it reports a hit on a page nothing could have cached
example : optTrace 0 ([] : List ℕ) [1, 1] = [.miss 1 none, .hit 1] := rfl

example : lruMisses 2 ([] : List ℕ) [0, 1, 0, 2, 0, 1] = 4 ∧
    policyMisses (fifoStep 2) ([] : List ℕ) [0, 1, 0, 2, 0, 1] = 5 := by decide

end Cslib.Algorithms.Lean.Online.PagingMissAPITests
