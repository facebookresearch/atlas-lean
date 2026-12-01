/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Algorithms.Lean.Online.CompetitiveFramework
public import CSLibExt.Algorithms.Lean.Online.PagingSourceEndpoint

/-!
# Paging in the competitive framework

`pagingProblem k c₀` is paging with a cache of `k` pages started from a legal cache `c₀`: every
request sequence is legal, an answer is a cache event, a trace is feasible when its events lead
from `c₀` by legal transitions of `cacheLTS k` and each event serves the page requested with it,
and the cost of a trace is its number of misses. `lruStrategy k c₀` answers each request with the
event of LRU at the cache that LRU holds after the earlier requests, started from `c₀`. The
strategy and the optimum start from the same cache `c₀`: `lru_competitive` allows any two legal
caches, so this is a special case of it.

* `run_lruStrategy` and `algCost_lruStrategy`: the answers of the strategy are LRU's trace, and
  its cost is the number of misses of that trace.
* `lruStrategy_feasible k c₀`: the strategy is feasible, for every capacity.
* `paging_optCost k c₀ σ`: the offline optimum is the number of misses of the furthest-in-future
  manager from `c₀`, for every capacity.
* `lruStrategy_competitive hk c₀`, with `hk : 1 ≤ k`:
  `Competitive (pagingProblem k c₀) (lruStrategy k c₀.1) k k`.

The hypothesis `1 ≤ k` cannot be dropped: with no cache slot, LRU and the optimum both miss every
request, so `ALG ≤ 0 * OPT + 0` fails on one request.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.CompetitiveFramework

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.PagingSourceEndpoint

variable {α : Type*} [DecidableEq α]

/-- **Paging as an online problem.** For a capacity $k$ and a legal cache $c_0$ (a list of
distinct pages, at most $k$ of them), the online problem whose requests are pages and whose
answers are cache events: every request sequence is legal; a trace of requests and answers is
feasible when its events lead from $c_0$ to some cache by legal cache transitions with capacity
$k$ and each event serves the page requested with it; the cost of a trace is its number of
misses. -/
def pagingProblem (k : ℕ) (c₀ : LegalCache α k) : OnlineProblem α (CacheEvent α) where
  legal _ := True
  legal_nil := trivial
  legal_prefix _ := trivial
  feasible τ := (∃ c, (cacheLTS k).MTr c₀.1 (τ.map Prod.snd) c) ∧ ∀ x ∈ τ, x.2.request = x.1
  feasible_nil := ⟨⟨c₀.1, Cslib.LTS.MTr.refl⟩, fun _ h => absurd h List.not_mem_nil⟩
  feasible_prefix := by
    intro τ τ' h
    obtain ⟨⟨c, hc⟩, hreq⟩ := h
    rw [List.map_append] at hc
    obtain ⟨s, hs, -⟩ := Cslib.LTS.MTr.split hc
    exact ⟨⟨s, hs⟩, fun x hx => hreq x (List.mem_append_left _ hx)⟩
  feasible_requests _ := trivial
  nonblocking := by
    intro τ r h _
    obtain ⟨⟨c, hc⟩, hreq⟩ := h
    obtain ⟨hnd, hck⟩ := cacheLTS_mtr_valid hc c₀.2.1 c₀.2.2
    refine ⟨lruEvent k c r, ⟨lruStep k c r, ?_⟩, ?_⟩
    · rw [List.map_append]
      exact Cslib.LTS.MTr.comp _ hc (Cslib.LTS.MTr.single _ (lru_tr r hnd hck))
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hreq x hx
      · rw [List.mem_singleton.1 hx]
        unfold lruEvent
        split_ifs <;> rfl
  cost τ := (misses (τ.map Prod.snd) : ℝ)
  cost_nonneg _ := Nat.cast_nonneg _

/-- **LRU as a strategy.** For a capacity $k$ and an initial cache $c_0$, the strategy that answers
a request $p$ that follows the requests $\sigma$ with the event of one LRU step with capacity $k$
serving $p$ from the cache that LRU holds after serving $\sigma$ from $c_0$. On the empty history,
which no run asks about, it answers with a hit on the default page. -/
def lruStrategy [Inhabited α] (k : ℕ) (c₀ : List α) : Strategy α (CacheEvent α) :=
  fun σ => match σ.reverse with
    | [] => .hit default
    | p :: pastRev => lruEvent k (lruCache k c₀ pastRev.reverse) p

/-- **The LRU strategy runs LRU.** For every capacity $k$, initial cache $c_0$ and request
sequence $\sigma$, the answers of the LRU strategy on $\sigma$ are, in order, the events that LRU
with capacity $k$ emits when serving $\sigma$ from $c_0$. -/
theorem run_lruStrategy [Inhabited α] (k : ℕ) (c₀ σ : List α) :
    (run (lruStrategy k c₀) σ).map Prod.snd = lruTrace k c₀ σ := by
  have helper : ∀ (past τ : List α),
      (runFrom (lruStrategy k c₀) past τ).map Prod.snd =
        lruTrace k (lruCache k c₀ past) τ := by
    intro past τ
    induction τ generalizing past with
    | nil => rfl
    | cons p τ ih =>
        have hs : lruStrategy k c₀ (past ++ [p]) =
            lruEvent k (lruCache k c₀ past) p := by
          simp [lruStrategy]
        have hc : lruCache k c₀ (past ++ [p]) =
            lruStep k (lruCache k c₀ past) p := by
          simp [lruCache, List.foldl_append]
        simp only [runFrom, List.map_cons, hs, ih, hc, lruTrace]
  have h := helper [] σ
  simpa [run, lruCache] using h

/-- **Cost of the LRU strategy.** For every capacity $k$, legal cache $c_0$ and request sequence
$\sigma$, the cost of the LRU strategy from $c_0$ on $\sigma$ in paging with capacity $k$ from
$c_0$ is the number of misses of the trace that LRU with capacity $k$ emits when serving $\sigma$
from $c_0$. -/
theorem algCost_lruStrategy [Inhabited α] (k : ℕ) (c₀ : LegalCache α k) (σ : List α) :
    algCost (pagingProblem k c₀) (lruStrategy k c₀.1) σ = (misses (lruTrace k c₀.1 σ) : ℝ) := by
  change (misses ((run (lruStrategy k c₀.1) σ).map Prod.snd) : ℝ) = _
  rw [run_lruStrategy]

/-- **The LRU strategy is feasible.** For every capacity $k$ and legal cache $c_0$, the LRU
strategy from $c_0$ produces a feasible trace of paging with capacity $k$ from $c_0$ on every
request sequence. -/
theorem lruStrategy_feasible [Inhabited α] (k : ℕ) (c₀ : LegalCache α k) :
    StrategyFeasible (pagingProblem k c₀) (lruStrategy k c₀.1) := by
  intro σ _
  obtain ⟨hmtr, hreq, -⟩ := lruTrace_spec (k := k) c₀.1 σ c₀.2.1 c₀.2.2
  refine ⟨⟨lruCache k c₀.1 σ, ?_⟩, ?_⟩
  · rw [run_lruStrategy]
    exact hmtr
  · have e : (run (lruStrategy k c₀.1) σ).map (fun x => x.2.request)
        = ((run (lruStrategy k c₀.1) σ).map Prod.snd).map CacheEvent.request := by
      rw [List.map_map]
      rfl
    have h : (run (lruStrategy k c₀.1) σ).map (fun x => x.2.request)
        = (run (lruStrategy k c₀.1) σ).map Prod.fst := by
      rw [e, run_lruStrategy, hreq, run_map_fst]
    exact List.map_inj_left.1 h

/-- **The offline optimum of paging.** For every capacity $k$, legal cache $c_0$ and request
sequence $\sigma$, the offline optimum of paging with capacity $k$ from $c_0$ on $\sigma$ is the
number of misses of the furthest-in-future manager with capacity $k$ serving $\sigma$ from
$c_0$. -/
theorem paging_optCost (k : ℕ) (c₀ : LegalCache α k) (σ : List α) :
    optCost (pagingProblem k c₀) σ =
      ENNReal.ofReal (misses (furthestInFuture k σ c₀.1).1 : ℝ) := by
  obtain ⟨hleg, hreq, hmin⟩ := offline_optimum k c₀.2.1 c₀.2.2 σ
  apply le_antisymm
  · set ev := (furthestInFuture k σ c₀.1).1
    have hfst : (ev.map fun e => (e.request, e)).map Prod.fst = σ := by
      rw [List.map_map]
      exact hreq
    have hsnd : (ev.map fun e => (e.request, e)).map Prod.snd = ev := by
      rw [List.map_map]
      exact List.map_id' ev
    have hfeas : (pagingProblem k c₀).feasible (ev.map fun e => (e.request, e)) := by
      refine ⟨⟨(furthestInFuture k σ c₀.1).2, ?_⟩, ?_⟩
      · rw [hsnd]
        exact hleg
      · intro x hx
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
        rfl
    calc optCost (pagingProblem k c₀) σ
        ≤ ENNReal.ofReal ((pagingProblem k c₀).cost (ev.map fun e => (e.request, e))) :=
          optCost_le _ hfeas hfst
      _ = ENNReal.ofReal (misses ev : ℝ) := by
          change ENNReal.ofReal (misses ((ev.map fun e => (e.request, e)).map Prod.snd) : ℝ) = _
          rw [hsnd]
  · unfold optCost
    apply le_iInf₂
    intro τ hτ
    obtain ⟨⟨⟨c, hc⟩, hreqτ⟩, hmap⟩ := hτ
    apply ENNReal.ofReal_le_ofReal
    have hreqs : (τ.map Prod.snd).map CacheEvent.request = σ := by
      rw [List.map_map, ← hmap]
      exact List.map_congr_left fun x hx => hreqτ x hx
    change (misses (furthestInFuture k σ c₀.1).1 : ℝ) ≤ (misses (τ.map Prod.snd) : ℝ)
    exact_mod_cast hmin (τ.map Prod.snd) c hc hreqs

/-- **LRU is $(k, k)$-competitive in the framework.** Let $k \ge 1$ and let $c_0$ be a legal cache
(a list of distinct pages, at most $k$ of them). In paging with capacity $k$ from $c_0$, the LRU
strategy from $c_0$ is feasible, and on every request sequence $\sigma$ its cost is at most
$k \cdot \mathrm{OPT}(\sigma) + k$, where $\mathrm{OPT}(\sigma)$ is the offline optimum. -/
theorem lruStrategy_competitive [Inhabited α] {k : ℕ} (hk : 1 ≤ k) (c₀ : LegalCache α k) :
    Competitive (pagingProblem k c₀) (lruStrategy k c₀.1) k k := by
  refine ⟨Nat.cast_nonneg k, Nat.cast_nonneg k, lruStrategy_feasible k c₀, fun σ _ => ?_⟩
  rw [algCost_lruStrategy, paging_optCost]
  have h := (lru_competitive hk c₀.2.1 c₀.2.2 c₀.2.1 c₀.2.2 σ).2.2
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg k)]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast h


end Cslib.Algorithms.Lean.Online.CompetitiveFramework
