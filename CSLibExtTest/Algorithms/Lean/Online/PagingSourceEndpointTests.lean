/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.PagingSourceEndpoint

/-!
# Paging source endpoint tests

Closed checks of the endpoint clauses and their boundaries: the additive term is needed and
attained when the initial caches differ, the bounds fail at `k = 0`, the empty request sequence
gives no misses at every capacity, LRU, FIFO and the optimum agree at `k = 1`, FIFO is a
separate clause (it misses more than LRU on `0 1 0 2 0 1`), the ratio condition of the lower
bound cannot be weakened to `c ≤ k * d`, and LRU's trace needs a legal initial cache.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.PagingSourceEndpoint

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.PagingMissAPI

#check @offline_optimum
#check @lru_competitive
#check @fifo_competitive
#check @deterministic_lower_bound
#check @legal_lower_bound
#check @capacity_one

/-- The optimum on `2, 3` from the cache `2, 3` hits twice. -/
private theorem opt_two_three : misses (furthestInFuture 2 [2, 3] [2, 3]).1 = 0 := by
  rw [(furthestInFuture_cons 2 2 [3] [2, 3] (by decide) (by decide)).1 (by decide),
    (furthestInFuture_cons 2 3 [] [2, 3] (by decide) (by decide)).1 (by decide),
    furthestInFuture_nil]
  decide

-- `k = 1`, LRU from `[0]`, the optimum from `[1]`, requests `[1]`: without the additive term
-- the bound fails
example : misses (lruTrace 1 [0] [1]) = 1 ∧ misses (furthestInFuture 1 [1] [1]).1 = 0 ∧
    ¬ misses (lruTrace 1 [0] [1]) ≤ 1 * misses (furthestInFuture 1 [1] [1]).1 := by
  have h : misses (furthestInFuture 1 [1] [1]).1 = 0 := by
    rw [(furthestInFuture_cons 1 1 [] [1] (by decide) (by decide)).1 (by decide),
      furthestInFuture_nil]
    decide
  refine ⟨by decide, h, ?_⟩
  rw [h]
  decide

-- `k = 2` with disjoint initial caches: LRU misses exactly `k * OPT + k` times
example : misses (lruTrace 2 [0, 1] [2, 3]) =
    2 * misses (furthestInFuture 2 [2, 3] [2, 3]).1 + 2 := by
  rw [opt_two_three]
  decide

-- the same instance through the endpoint clause, and FIFO attains the bound too
example : misses (lruTrace 2 [0, 1] [2, 3]) ≤
    2 * misses (furthestInFuture 2 [2, 3] [2, 3]).1 + 2 :=
  (lru_competitive (by decide) (c := [0, 1]) (by decide) (by decide) (by decide) (by decide)
    [2, 3]).2.2

example : policyMisses (fifoStep 2) [0, 1] [2, 3] =
    2 * misses (furthestInFuture 2 [2, 3] [2, 3]).1 + 2 := by
  rw [opt_two_three]
  decide

-- `k = 0`: every request misses for LRU and the optimum, so `1 ≤ k` is needed
example : ¬ misses (lruTrace 0 ([] : List ℕ) [0]) ≤
    0 * misses (furthestInFuture 0 [0] ([] : List ℕ)).1 + 0 := by
  rw [furthestInFuture_zero_capacity]
  decide

-- the optimum clause holds at `k = 0`
example (σ : List ℕ) : ∀ (events : List (CacheEvent ℕ)) (cf : List ℕ),
    (cacheLTS 0).MTr [] events cf → events.map CacheEvent.request = σ →
      misses (furthestInFuture 0 σ []).1 ≤ misses events :=
  (offline_optimum 0 List.nodup_nil (le_refl 0) σ).2.2

-- the empty request sequence: no misses at any capacity, from any lists
example (k : ℕ) (c c₀ : List ℕ) :
    misses (lruTrace k c []) = 0 ∧ policyMisses (fifoStep k) c [] = 0 ∧
      misses (furthestInFuture k [] c₀).1 = 0 ∧
      misses (lruTrace k c []) ≤ k * misses (furthestInFuture k [] c₀).1 + k :=
  ⟨rfl, rfl, by rw [furthestInFuture_nil]; rfl, Nat.zero_le _⟩

-- `k = 1`: LRU, FIFO and the optimum agree from the same cache
example : misses (furthestInFuture 1 [1, 1, 2, 1, 2, 2] ([] : List ℕ)).1 = 4 ∧
    policyMisses (fifoStep 1) [] [1, 1, 2, 1, 2, 2] = 4 := by
  obtain ⟨h1, h2⟩ := capacity_one (c := ([] : List ℕ)) (by decide) [1, 1, 2, 1, 2, 2]
  exact ⟨by rw [← h1]; decide, by rw [h2, ← h1]; decide⟩

-- FIFO is a separate clause: its trace misses 5 times on `0 1 0 2 0 1` with two slots, LRU 4
example : ∃ events : List (CacheEvent ℕ), misses events = 5 ∧
    misses (lruTrace 2 [] [0, 1, 0, 2, 0, 1]) = 4 ∧
    misses events ≤ 2 * misses (furthestInFuture 2 [0, 1, 0, 2, 0, 1] []).1 + 2 := by
  obtain ⟨events, -, -, hmiss, hle⟩ := fifo_competitive (α := ℕ) (k := 2) (by decide)
    List.nodup_nil (by decide) List.nodup_nil (by decide) [0, 1, 0, 2, 0, 1]
  exact ⟨events, by rw [hmiss]; decide, by decide, hle⟩

-- the ratio condition is sharp: with `c = k * d` LRU satisfies the bound for `b = k * d`
example (k d : ℕ) (hk : 1 ≤ k) : ¬ ∃ σ : List (Fin (k + 1)),
    k * d * misses (furthestInFuture k σ []).1 + k * d <
      d * (lruPager (Fin (k + 1)) k).misses (lruPager (Fin (k + 1)) k).init σ := by
  rintro ⟨σ, hσ⟩
  have h := (lru_competitive hk List.nodup_nil (Nat.zero_le k) List.nodup_nil (Nat.zero_le k)
    σ).2.2
  rw [(lruTrace_spec [] σ List.nodup_nil (Nat.zero_le k)).2.2] at h
  have hl : (lruPager (Fin (k + 1)) k).misses (lruPager (Fin (k + 1)) k).init σ =
      lruMisses k [] σ := lruPager_misses _ σ
  rw [hl] at hσ
  have := Nat.mul_le_mul_left d h
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d k] at this
  omega

-- the lower bound from an arbitrary state, at ratio `5 / 2 < 3`
example (A : OnlinePager (Fin 4) 3) (q : A.State) (b : ℕ) :
    ∃ σ : List (Fin 4), 5 * misses (furthestInFuture 3 σ []).1 + b < 2 * A.misses q σ :=
  deterministic_lower_bound (by decide) A q (by decide) b

-- the trace form for FIFO, whose steps are legal
example (q : (fifoPager (Fin 4) 3).State) (b : ℕ) :
    ∃ (σ : List (Fin 4)) (events : List (CacheEvent (Fin 4))),
      (cacheLTS 3).MTr q.1 events (σ.foldl (fifoPager (Fin 4) 3).step q).1 ∧
      events.map CacheEvent.request = σ ∧
      5 * misses (furthestInFuture 3 σ []).1 + b < 2 * misses events :=
  legal_lower_bound (by decide) (fifoPager (Fin 4) 3) (fun q p => exists_tr_fifoStep q.2.2 p) q
    (by decide) b

-- LRU's trace needs a legal initial cache: from `[0, 1]` with one slot the count is still
-- `lruMisses`, but the first step is not a legal transition
example : misses (lruTrace 1 [0, 1] [2]) = lruMisses 1 [0, 1] [2] ∧
    ¬ (cacheLTS 1).Tr [0, 1] (lruEvent 1 [0, 1] 2) (lruStep 1 [0, 1] 2) := by
  refine ⟨by decide, ?_⟩
  simp [cacheLTS, lruEvent]

#print axioms offline_optimum
#print axioms lru_competitive
#print axioms fifo_competitive
#print axioms deterministic_lower_bound
#print axioms legal_lower_bound
#print axioms capacity_one

end Cslib.Algorithms.Lean.Online.PagingSourceEndpoint
