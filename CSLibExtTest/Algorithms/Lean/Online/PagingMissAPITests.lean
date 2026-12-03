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

namespace Cslib.Algorithms.Lean.Online.PagingMissAPI

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.MarkingPaging

variable {α : Type*} [DecidableEq α]

#check isMiss_eq_of_tr
#check exists_trace_of_tr
#check exists_tr_fifoStep
#check exists_trace_fifoStep
#check misses_eq_lruMisses_one

example {k : ℕ} (q : (fifoPager α k).State) (σ : List α) :
    ∃ events : List (CacheEvent α),
      (cacheLTS k).MTr ((fifoPager α k).cache q) events
        ((fifoPager α k).cache (σ.foldl (fifoPager α k).step q)) ∧
      events.map CacheEvent.request = σ ∧ misses events = (fifoPager α k).misses q σ :=
  exists_trace_of_tr (fifoPager α k) (fun q p => exists_tr_fifoStep q.2.2 p) q σ

example (R : EvictionRule α) {k : ℕ} (s : MarkState α k) (σ : List α) :
    ∃ events : List (CacheEvent α),
      (cacheLTS k).MTr ((markingPager R k).cache s) events
        ((markingPager R k).cache (σ.foldl (markingPager R k).step s)) ∧
      events.map CacheEvent.request = σ ∧ misses events = (markingPager R k).misses s σ :=
  exists_trace_of_tr (markingPager R k)
    (fun s p => ⟨markEvent R s p, markEvent_request R s p, markStep_tr R s p⟩) s σ

example {k : ℕ} (q : (fifoPager α k).State) (σ : List α) :
    ∃ events : List (CacheEvent α), (cacheLTS k).MTr q.1 events (σ.foldl (fifoStep k) q.1) ∧
      events.map CacheEvent.request = σ ∧ misses events = (fifoPager α k).misses q σ := by
  obtain ⟨events, h1, h2, h3⟩ := exists_trace_fifoStep q.2.2 σ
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

end Cslib.Algorithms.Lean.Online.PagingMissAPI
