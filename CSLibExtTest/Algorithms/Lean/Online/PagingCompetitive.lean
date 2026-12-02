/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Algorithms.Lean.Online.PagingCompetitive

/-!
# Tests for paging in the competitive framework

These sections check the LRU instance of the competitive framework: the definitions of
`pagingProblem` and `lruStrategy` on concrete traces, the boundary cases `k = 1` and the empty
request sequence, and that the instance fails without `1 ≤ k`, with a ratio below `k = 2` (`1`
with additive `1`, and `k - 1` with additive `k`), with LRU started from another cache, with the
optimum read from the empty cache or as LRU's cost, and with a feasibility that lets an event
serve another page.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.OnlineAuditTests

universe u

/-! ### LRU in the framework: the new declarations -/

section LRU

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.CompetitiveFramework

example {α : Type u} [DecidableEq α] [Inhabited α] (k : ℕ) (c₀ σ : List α) :
    (run (lruStrategy k c₀) σ).map Prod.snd = lruTrace k c₀ σ :=
  run_lruStrategy k c₀ σ

example {α : Type u} [DecidableEq α] [Inhabited α] (k : ℕ) (c₀ : LegalCache α k)
    (σ : List α) :
    algCost (pagingProblem k c₀) (lruStrategy k c₀.1) σ = (misses (lruTrace k c₀.1 σ) : ℝ) :=
  algCost_lruStrategy k c₀ σ

example {α : Type u} [DecidableEq α] [Inhabited α] (k : ℕ) (c₀ : LegalCache α k) :
    StrategyFeasible (pagingProblem k c₀) (lruStrategy k c₀.1) :=
  lruStrategy_feasible k c₀

example {α : Type u} [DecidableEq α] (k : ℕ) (c₀ : LegalCache α k) (σ : List α) :
    optCost (pagingProblem k c₀) σ =
      ENNReal.ofReal (misses (furthestInFuture k σ c₀.1).1 : ℝ) :=
  paging_optCost k c₀ σ

example {α : Type u} [DecidableEq α] [Inhabited α] {k : ℕ} (hk : 1 ≤ k)
    (c₀ : LegalCache α k) :
    Competitive (pagingProblem k c₀) (lruStrategy k c₀.1) k k :=
  lruStrategy_competitive hk c₀

-- the definitions: every sequence is legal, feasibility is a legal event trace from `c₀` whose
-- events serve their requests, and the cost is the number of misses
example {α : Type u} [DecidableEq α] (k : ℕ) (c₀ : LegalCache α k) (σ : List α) :
    (pagingProblem k c₀).legal σ :=
  trivial

example {α : Type u} [DecidableEq α] (k : ℕ) (c₀ : LegalCache α k)
    (τ : List (α × CacheEvent α)) :
    (pagingProblem k c₀).feasible τ ↔
      (∃ c, (cacheLTS k).MTr c₀.1 (τ.map Prod.snd) c) ∧ ∀ x ∈ τ, x.2.request = x.1 :=
  Iff.rfl

example {α : Type u} [DecidableEq α] (k : ℕ) (c₀ : LegalCache α k)
    (τ : List (α × CacheEvent α)) :
    (pagingProblem k c₀).cost τ = (misses (τ.map Prod.snd) : ℝ) :=
  rfl

/-- Two slots, empty initial cache. -/
private abbrev e2 : LegalCache ℕ 2 := ⟨[], List.nodup_nil, Nat.zero_le 2⟩

/-- One slot, initial cache `0`. -/
private abbrev z1 : LegalCache ℕ 1 := ⟨[0], List.nodup_singleton 0, le_refl 1⟩

/-- One slot, initial cache `1`. -/
private abbrev o1 : LegalCache ℕ 1 := ⟨[1], List.nodup_singleton 1, le_refl 1⟩

/-- No slot, empty initial cache. -/
private abbrev e0 : LegalCache ℕ 0 := ⟨[], List.nodup_nil, le_refl 0⟩

-- the answers of LRU on `0 1 2` with two slots: two misses without eviction, then a miss that
-- evicts `0`, the least recently used page
example : (run (lruStrategy 2 ([] : List ℕ)) [0, 1, 2]).map Prod.snd =
    [.miss 0 none, .miss 1 none, .miss 2 (some 0)] :=
  rfl

-- a hit refreshes recency: on `0 1 0 2 1` the evictions are `1` then `0`
example : (run (lruStrategy 2 ([] : List ℕ)) [0, 1, 0, 2, 1]).map Prod.snd =
    [.miss 0 none, .miss 1 none, .hit 0, .miss 2 (some 1), .miss 1 (some 0)] :=
  rfl

-- the initial cache fixes the initial recency order: from `[0, 1]`, `2` evicts `1`
example : (run (lruStrategy 2 [0, 1]) [2]).map Prod.snd = [.miss 2 (some 1)] :=
  rfl

-- a miss on `0` and then a hit on `0` is feasible from the empty cache and costs one miss
example : (pagingProblem 2 e2).feasible [(0, .miss 0 none), (0, .hit 0)] ∧
    (pagingProblem 2 e2).cost [(0, .miss 0 none), (0, .hit 0)] = 1 := by
  refine ⟨⟨⟨[0], ?_⟩, ?_⟩, ?_⟩
  · exact .stepL (s2 := [0]) ⟨by decide, Or.inr ⟨by decide, List.Perm.refl _⟩⟩
      (.stepL ⟨by decide, List.Perm.refl _⟩ .refl)
  · decide
  · change ((misses [CacheEvent.miss 0 none, CacheEvent.hit 0] : ℕ) : ℝ) = 1
    have h : misses [CacheEvent.miss (0 : ℕ) none, CacheEvent.hit 0] = 1 := by decide
    rw [h]
    norm_num

-- a hit on a page that is not cached is not feasible
example : ¬ (pagingProblem 2 e2).feasible [(0, .hit 0)] := by
  rintro ⟨⟨c, hc⟩, -⟩
  obtain ⟨s, htr, -⟩ := Cslib.LTS.MTr.cons_iff.1 hc
  exact absurd htr.1 (by decide)

-- an event must serve the page requested with it
example : ¬ (pagingProblem 1 z1).feasible [(1, .hit 0)] := by
  rintro ⟨-, h⟩
  exact absurd (h _ List.mem_cons_self) (by decide)

/-- The optimum on `0 1 2 0 1 2` with two slots from the empty cache misses four times. -/
private theorem fif_six : misses (furthestInFuture 2 [0, 1, 2, 0, 1, 2] ([] : List ℕ)).1 = 4 := by
  rw [(furthestInFuture_cons 2 0 [1, 2, 0, 1, 2] [] (by decide) (by decide)).2.2.1
      (by decide) (by decide),
    (furthestInFuture_cons 2 1 [2, 0, 1, 2] [0] (by decide) (by decide)).2.2.1
      (by decide) (by decide),
    (furthestInFuture_cons 2 2 [0, 1, 2] [1, 0] (by decide) (by decide)).2.2.2
      (by decide) (by decide) (by decide) 1 (by decide),
    show ([1, 0] : List ℕ).erase 1 = [0] from rfl,
    (furthestInFuture_cons 2 0 [1, 2] [2, 0] (by decide) (by decide)).1 (by decide),
    (furthestInFuture_cons 2 1 [2] [2, 0] (by decide) (by decide)).2.2.2
      (by decide) (by decide) (by decide) 0 (by decide),
    show ([2, 0] : List ℕ).erase 0 = [2] from rfl,
    (furthestInFuture_cons 2 2 [] [1, 2] (by decide) (by decide)).1 (by decide),
    furthestInFuture_nil]
  decide

/-- The optimum on `(0 1 2)³` with two slots from the empty cache misses six times. -/
private theorem fif_nine :
    misses (furthestInFuture 2 [0, 1, 2, 0, 1, 2, 0, 1, 2] ([] : List ℕ)).1 = 6 := by
  rw [(furthestInFuture_cons 2 0 [1, 2, 0, 1, 2, 0, 1, 2] [] (by decide) (by decide)).2.2.1
      (by decide) (by decide),
    (furthestInFuture_cons 2 1 [2, 0, 1, 2, 0, 1, 2] [0] (by decide) (by decide)).2.2.1
      (by decide) (by decide),
    (furthestInFuture_cons 2 2 [0, 1, 2, 0, 1, 2] [1, 0] (by decide) (by decide)).2.2.2
      (by decide) (by decide) (by decide) 1 (by decide),
    show ([1, 0] : List ℕ).erase 1 = [0] from rfl,
    (furthestInFuture_cons 2 0 [1, 2, 0, 1, 2] [2, 0] (by decide) (by decide)).1 (by decide),
    (furthestInFuture_cons 2 1 [2, 0, 1, 2] [2, 0] (by decide) (by decide)).2.2.2
      (by decide) (by decide) (by decide) 0 (by decide),
    show ([2, 0] : List ℕ).erase 0 = [2] from rfl,
    (furthestInFuture_cons 2 2 [0, 1, 2] [1, 2] (by decide) (by decide)).1 (by decide),
    (furthestInFuture_cons 2 0 [1, 2] [1, 2] (by decide) (by decide)).2.2.2
      (by decide) (by decide) (by decide) 2 (by decide),
    show ([1, 2] : List ℕ).erase 2 = [1] from rfl,
    (furthestInFuture_cons 2 1 [2] [0, 1] (by decide) (by decide)).1 (by decide),
    (furthestInFuture_cons 2 2 [] [0, 1] (by decide) (by decide)).2.2.2
      (by decide) (by decide) (by decide) 0 (by decide),
    show ([0, 1] : List ℕ).erase 0 = [1] from rfl,
    furthestInFuture_nil]
  decide

-- LRU misses all six requests, the optimum four: `6 ≤ 2 * 4 + 2`
example : algCost (pagingProblem 2 e2) (lruStrategy 2 e2.1) [0, 1, 2, 0, 1, 2] = 6 ∧
    optCost (pagingProblem 2 e2) [0, 1, 2, 0, 1, 2] = ENNReal.ofReal 4 := by
  rw [algCost_lruStrategy, paging_optCost, fif_six]
  refine ⟨?_, by norm_num⟩
  have h : misses (lruTrace 2 ([] : List ℕ) [0, 1, 2, 0, 1, 2]) = 6 := by decide
  rw [h]
  norm_num

example : ENNReal.ofReal (algCost (pagingProblem 2 e2) (lruStrategy 2 e2.1) [0, 1, 2, 0, 1, 2]) ≤
    ENNReal.ofReal 2 * optCost (pagingProblem 2 e2) [0, 1, 2, 0, 1, 2] + ENNReal.ofReal 2 := by
  have h := (lruStrategy_competitive (by decide) e2).2.2.2 [0, 1, 2, 0, 1, 2] trivial
  exact_mod_cast h

-- `k = 1`: LRU is optimal, so it is strictly `1`-competitive from every cache of at most one page
example (c₀ : LegalCache ℕ 1) :
    StrictCompetitive (pagingProblem 1 c₀) (lruStrategy 1 c₀.1) 1 := by
  refine ⟨zero_le_one, le_refl 0, lruStrategy_feasible 1 c₀, fun σ _ => ?_⟩
  rw [algCost_lruStrategy, paging_optCost, (Online.PagingSourceEndpoint.capacity_one c₀.2.2 σ).1]
  simp

-- the empty request sequence costs nothing, for LRU and for the optimum, at every capacity
example (k : ℕ) (c₀ : LegalCache ℕ k) :
    algCost (pagingProblem k c₀) (lruStrategy k c₀.1) [] = 0 ∧
      optCost (pagingProblem k c₀) [] = 0 := by
  rw [algCost_lruStrategy, paging_optCost, furthestInFuture_nil]
  exact ⟨by simp [lruTrace, misses], by simp [misses]⟩

/-! ### LRU in the framework: near misses -/

-- `1 ≤ k` is needed: with no slot, one request costs LRU one miss and `0 * OPT + 0 = 0`
example : ¬ Competitive (pagingProblem 0 e0) (lruStrategy 0 e0.1) 0 0 := by
  rintro ⟨-, -, -, h⟩
  have h1 := h [0] trivial
  rw [algCost_lruStrategy, paging_optCost, furthestInFuture_zero_capacity] at h1
  have h2 : misses (lruTrace 0 ([] : List ℕ) [0]) = 1 := by decide
  rw [h2] at h1
  norm_num [misses] at h1

-- the ratio `1 < 2` fails with the additive constant `1`: `6 > 1 * 4 + 1`
example : ¬ Competitive (pagingProblem 2 e2) (lruStrategy 2 e2.1) 1 1 := by
  rintro ⟨-, -, -, h⟩
  have h1 := h [0, 1, 2, 0, 1, 2] trivial
  rw [algCost_lruStrategy, paging_optCost, fif_six] at h1
  have h2 : misses (lruTrace 2 ([] : List ℕ) [0, 1, 2, 0, 1, 2]) = 6 := by decide
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

-- the ratio `k - 1` fails even with the additive constant `k`: at `k = 2`, LRU misses all nine
-- requests of `(0 1 2)³` and the optimum six, and `9 > 1 * 6 + 2`
example : ¬ Competitive (pagingProblem 2 e2) (lruStrategy 2 e2.1) ((2 : ℕ) - 1 : ℝ) (2 : ℕ) := by
  rintro ⟨-, -, -, h⟩
  have h1 := h [0, 1, 2, 0, 1, 2, 0, 1, 2] trivial
  rw [algCost_lruStrategy, paging_optCost, fif_nine] at h1
  have h2 : misses (lruTrace 2 ([] : List ℕ) [0, 1, 2, 0, 1, 2, 0, 1, 2]) = 9 := by decide
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

-- the strategy must start from the problem's cache: LRU from `0` hits `0`, which is not cached
-- in the problem started from `1`
example : ¬ StrategyFeasible (pagingProblem 1 o1) (lruStrategy 1 [0]) := by
  intro h
  obtain ⟨⟨c, hc⟩, -⟩ := h [0] trivial
  have hev : (run (lruStrategy 1 [0]) [0]).map Prod.snd = [.hit 0] := rfl
  rw [hev] at hc
  obtain ⟨s, htr, -⟩ := Cslib.LTS.MTr.cons_iff.1 hc
  exact absurd htr.1 (by decide)

-- the optimum starts from `c₀`, not from the empty cache: from `0` the request `0` is a hit
example : optCost (pagingProblem 1 z1) [0] = 0 ∧
    misses (furthestInFuture 1 [0] ([] : List ℕ)).1 = 1 := by
  rw [paging_optCost, (furthestInFuture_cons 1 0 [] [0] (by decide) (by decide)).1 (by decide),
    (furthestInFuture_cons 1 0 [] [] (by decide) (by decide)).2.2.1 (by decide) (by decide),
    furthestInFuture_nil]
  exact ⟨by simp [misses], by decide⟩

-- an event must serve its own page: from `0`, the request `1` costs one miss, while a hit on `0`
-- would serve it for free if the request condition were dropped
example : optCost (pagingProblem 1 z1) [1] = ENNReal.ofReal 1 ∧
    (∃ c, (cacheLTS 1).MTr [0] [CacheEvent.hit 0] c) := by
  refine ⟨?_, ⟨[0], .stepL ⟨by decide, List.Perm.refl _⟩ .refl⟩⟩
  rw [paging_optCost, (furthestInFuture_cons 1 1 [] [0] (by decide) (by decide)).2.2.2
      (by decide) (by decide) (by decide) 0 (by decide), furthestInFuture_nil]
  norm_num [misses]

end LRU

#print axioms Cslib.Algorithms.Lean.Online.CompetitiveFramework.run_lruStrategy
#print axioms Cslib.Algorithms.Lean.Online.CompetitiveFramework.algCost_lruStrategy
#print axioms Cslib.Algorithms.Lean.Online.CompetitiveFramework.lruStrategy_feasible
#print axioms Cslib.Algorithms.Lean.Online.CompetitiveFramework.paging_optCost
#print axioms Cslib.Algorithms.Lean.Online.CompetitiveFramework.lruStrategy_competitive

end Cslib.Algorithms.Lean.OnlineAuditTests
