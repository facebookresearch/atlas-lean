/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.OnlineAudit

/-!
# Tests for the index of classic competitive results

Each `example` that ends in a provider's name restates a declaration listed in
`CSLibExt/Algorithms/Lean/Online/OnlineAudit.lean` with its hypotheses, so that a provider change
that adds or changes a hypothesis, a conclusion or a definition breaks this file. Each algorithm is
also checked on one concrete input: break-even ski rental on a season of five days,
move-to-front on three requests, greedy matching on the tight example, Next Fit on three items
and LRU against the optimum on six requests.

The last sections check the LRU instance of the competitive framework: the definitions of
`pagingProblem` and `lruStrategy` on concrete traces, the boundary cases `k = 1` and the empty
request sequence, and that the instance fails without `1 ≤ k`, with a ratio below `k = 2` (`1`
with additive `1`, and `k - 1` with additive `k`), with LRU started from another cache, with the
optimum read from the empty cache or as LRU's cost, and with a feasibility that lets an event
serve another page.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.OnlineAuditTests

universe u

/-! ### Ski rental -/

section SkiRental

open Cslib.Algorithms.Lean.Online.SkiRental

example {B : ℕ} (hB : 1 ≤ B) (d : ℕ) :
    B * cost B (breakEven B) d ≤ (2 * B - 1) * opt B d :=
  cost_breakEven_le hB d

example {B : ℕ} (hB : 1 ≤ B) (s : Strategy) :
    ∃ d, 0 < d ∧ (2 * B - 1) * opt B d ≤ B * cost B s d :=
  exists_pos_cost_ge hB s

-- `B = 3`, a season of `5` days: break-even pays `5` against `3`, and `3 * 5 = (2 * 3 - 1) * 3`,
-- so the ratio `2 - 1/B` is attained
example : cost 3 (breakEven 3) 5 = 5 ∧ opt 3 5 = 3 ∧
    3 * cost 3 (breakEven 3) 5 = (2 * 3 - 1) * opt 3 5 := by
  decide

end SkiRental

section SkiRentalFramework

open Cslib.Algorithms.Lean.Online.CompetitiveFramework

example {B : ℕ} (hB : 1 ≤ B) :
    Competitive (skiProblem B) (skiStrategy (Online.SkiRental.breakEven B))
      ((2 * B - 1 : ℝ) / B) 0 :=
  breakEven_competitive hB

example {B : ℕ} (hB : 1 ≤ B) : StrictLowerBound (skiProblem B) ((2 * B - 1 : ℝ) / B) :=
  ski_strictLowerBound hB

example {B : ℕ} (hB : 1 ≤ B) (cstar : ℝ) (hc : 0 < cstar) :
    ¬ AdditiveLowerBound (skiProblem B) cstar :=
  not_additiveLowerBound_ski hB cstar hc

example {B : ℕ} (hB : 1 ≤ B) :
    Competitive (skiProblem B) (skiStrategy (Online.SkiRental.breakEven B)) 0 (2 * B - 1 : ℝ) :=
  breakEven_additive_zero hB

-- `1 ≤ B` is needed: at `B = 0` the ratio `(2 * 0 - 1) / 0` is `0` in Lean, and break-even
-- (buying on day `0`, treated as renting forever) pays `1` on a season of one day
example : ¬ Competitive (skiProblem 0) (skiStrategy (Online.SkiRental.breakEven 0))
    ((2 * 0 - 1 : ℝ) / 0) 0 := by
  rintro ⟨-, -, -, h⟩
  have h1 := h [()] trivial
  rw [algCost_skiStrategy] at h1
  norm_num [Online.SkiRental.cost, Online.SkiRental.breakEven] at h1

-- no ratio below `2 - 1/B`: at `B = 2` break-even is not strictly `1`-competitive
example : ¬ StrictCompetitive (skiProblem 2) (skiStrategy (Online.SkiRental.breakEven 2)) 1 :=
  not_strictCompetitive_of_strictLowerBound _ _ (ski_strictLowerBound (by decide)) (by norm_num)

end SkiRentalFramework

/-! ### List update -/

section ListUpdate

open Cslib.Algorithms.Lean.Online.ListUpdate

example {α : Type u} [DecidableEq α] (σ : List α) {M : List α} (hnd : M.Nodup)
    (L : ℕ → List α) (J : ℕ → ℕ) (hL : ∀ t, (L t).Perm M) (h0 : L 0 = M)
    (hσ : ∀ x ∈ σ, x ∈ M) :
    mtfCost M σ + σ.length ≤ 2 * offlineCostFree L J σ :=
  mtfCost_le_free σ hnd L J hL h0 hσ

example {α : Type u} [DecidableEq α] (σ M : List α) (L : ℕ → List α) (J : ℕ → ℕ)
    (hnd : M.Nodup) (hL : ∀ t, (L t).Perm M) (hσ : ∀ x ∈ σ, x ∈ M) :
    mtfCost M σ + inv (mtfFinal M σ) (L σ.length) + σ.length ≤
      2 * offlineCostFree L J σ + inv M (L 0) :=
  mtfCost_add_inv_le_free σ M L J hnd hL hσ

example {α : Type u} [DecidableEq α] {M : List α} (hnd : M.Nodup) (hM : M ≠ [])
    (A : OnlineListUpdate α M) {c d b : ℕ} (h : c * (M.length + 1) < 2 * M.length * d) :
    ∃ σ : List α, (∀ x ∈ σ, x ∈ M) ∧ ∃ L : ℕ → List α, L 0 = M ∧ (∀ t, (L t).Perm M) ∧
      c * offlineCost L σ + d * b < d * A.cost A.init σ :=
  not_competitive hnd hM A h

-- from `0 1 2`, the requests `2 2 1` cost `3 + 1 + 3`
example : mtfCost [0, 1, 2] [2, 2, 1] = 7 := by
  decide

-- `L 0 = M` is needed: an offline list that starts as `1 0` and never moves serves `1 1 1` for
-- `3`, while move-to-front from `0 1` pays `4`, and `4 + 3 > 2 * 3`
example : ¬ mtfCost [0, 1] [1, 1, 1] + 3 ≤ 2 * offlineCostFree (fun _ => [1, 0]) (fun _ => 0)
    [1, 1, 1] := by
  decide

end ListUpdate

section ListUpdateFramework

open Cslib.Algorithms.Lean.Online.CompetitiveFramework

example {α : Type u} [DecidableEq α] {M : List α} (hnd : M.Nodup) :
    StrictCompetitive (listUpdateProblem M) (mtfStrategy M) 2 :=
  mtf_strictCompetitive hnd

example {α : Type u} [DecidableEq α] {M : List α} (hnd : M.Nodup) (hM : M ≠ []) :
    AdditiveLowerBound (listUpdateProblem M) ((2 * M.length : ℝ) / (M.length + 1)) :=
  listUpdate_additiveLowerBound hnd hM

end ListUpdateFramework

/-! ### Paging: the endpoint -/

section PagingEndpoint

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.PagingSourceEndpoint

example {α : Type u} [DecidableEq α] (k : ℕ) {c₀ : List α} (hnd : c₀.Nodup)
    (hck : c₀.length ≤ k) (σ : List α) :
    (cacheLTS k).MTr c₀ (furthestInFuture k σ c₀).1 (furthestInFuture k σ c₀).2 ∧
      (furthestInFuture k σ c₀).1.map CacheEvent.request = σ ∧
      ∀ (events : List (CacheEvent α)) (cf : List α), (cacheLTS k).MTr c₀ events cf →
        events.map CacheEvent.request = σ →
          misses (furthestInFuture k σ c₀).1 ≤ misses events :=
  offline_optimum k hnd hck σ

example {α : Type u} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) {c c₀ : List α}
    (hc : c.Nodup) (hck : c.length ≤ k) (hnd : c₀.Nodup) (hck₀ : c₀.length ≤ k)
    (σ : List α) :
    (cacheLTS k).MTr c (lruTrace k c σ) (lruCache k c σ) ∧
      (lruTrace k c σ).map CacheEvent.request = σ ∧
      misses (lruTrace k c σ) ≤ k * misses (furthestInFuture k σ c₀).1 + k :=
  lru_competitive hk hc hck hnd hck₀ σ

example {α : Type u} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) {c c₀ : List α}
    (hc : c.Nodup) (hck : c.length ≤ k) (hnd : c₀.Nodup) (hck₀ : c₀.length ≤ k)
    (σ : List α) :
    ∃ events : List (CacheEvent α),
      (cacheLTS k).MTr c events (σ.foldl (fifoStep k) c) ∧
      events.map CacheEvent.request = σ ∧
      misses events = policyMisses (fifoStep k) c σ ∧
      misses events ≤ k * misses (furthestInFuture k σ c₀).1 + k :=
  fifo_competitive hk hc hck hnd hck₀ σ

example {k : ℕ} (hk : 1 ≤ k) (A : OnlinePager (Fin (k + 1)) k) (q : A.State) {c d : ℕ}
    (hc : c < k * d) (b : ℕ) :
    ∃ σ : List (Fin (k + 1)),
      c * misses (furthestInFuture k σ []).1 + b < d * A.misses q σ :=
  deterministic_lower_bound hk A q hc b

example {k : ℕ} (hk : 1 ≤ k) (A : OnlinePager (Fin (k + 1)) k)
    (hstep : ∀ (q : A.State) (p : Fin (k + 1)), ∃ e : CacheEvent (Fin (k + 1)),
      e.request = p ∧ (cacheLTS k).Tr (A.cache q) e (A.cache (A.step q p)))
    (q : A.State) {c d : ℕ} (hc : c < k * d) (b : ℕ) :
    ∃ (σ : List (Fin (k + 1))) (events : List (CacheEvent (Fin (k + 1)))),
      (cacheLTS k).MTr (A.cache q) events (A.cache (σ.foldl A.step q)) ∧
      events.map CacheEvent.request = σ ∧
      c * misses (furthestInFuture k σ []).1 + b < d * misses events :=
  legal_lower_bound hk A hstep q hc b

example {α : Type u} [DecidableEq α] {c : List α} (hck : c.length ≤ 1) (σ : List α) :
    misses (lruTrace 1 c σ) = misses (furthestInFuture 1 σ c).1 ∧
      policyMisses (fifoStep 1) c σ = misses (furthestInFuture 1 σ c).1 :=
  capacity_one hck σ

end PagingEndpoint

/-! ### Online bipartite matching -/

section Matching

open Cslib.Algorithms.Lean.BipartiteMatching Cslib.Algorithms.Lean.Online.BipartiteMatching

example {a b : ℕ} (adj : Fin a → List (Fin b)) : IsMatching adj (pairs (greedyAll adj)) :=
  isMatching_greedyAll adj

example {a b : ℕ} (adj : Fin a → List (Fin b)) {M : Finset (Fin a × Fin b)}
    (hM : IsMatching adj M) : M.card ≤ 2 * (pairs (greedyAll adj)).card :=
  card_le_two_mul_greedyAll adj hM

example {a b : ℕ} (adj : Fin a → List (Fin b)) :
    (pairs (maxMatching adj)).card ≤ 2 * (pairs (greedyAll adj)).card :=
  card_maxMatching_le adj

/-- The tight example: left `0` adjacent to right `0, 1`, left `1` adjacent to right `0`. -/
private def tight : Fin 2 → List (Fin 2) := fun i => if i = 0 then [0, 1] else [0]

-- greedy matches one pair and the maximum matching two, so the factor `2` is attained, and
-- greedy is not a maximum matching
example : (pairs (greedyAll tight)).card = 1 ∧ (pairs (maxMatching tight)).card = 2 := by
  decide

example : (pairs (maxMatching tight)).card ≤ 2 * (pairs (greedyAll tight)).card :=
  card_maxMatching_le tight

end Matching

section MatchingArrivals

open Cslib.Algorithms.Lean.Online.MatchingLowerBound

example {a : ℕ} {σ : List (List (Fin a))} {M : Finset (Fin a × Fin σ.length)}
    (hM : BipartiteMatching.IsMatching (toAdj σ) M) :
    M.card ≤ 2 * matched greedyMatcher [] [] σ :=
  card_le_two_mul_matched_greedyMatcher hM

example (n : ℕ) : ∃ σ m, IsPerfect σ m ∧ m.length = 2 * n ∧
    2 * matched (greedyMatcher (a := 2 * n)) [] [] σ = m.length :=
  greedy_tight n

example (n : ℕ) {c d : ℕ} (hcd : d < 2 * c) {b : ℕ} (hb : b < n)
    (A : OnlineMatcher (2 * n)) :
    ∃ σ m, IsPerfect σ m ∧ d * matched A [] [] σ + b < c * m.length :=
  not_competitive_of_lt n hcd hb A

end MatchingArrivals

/-! ### Next Fit bin packing -/

section NextFit

open Cslib.Algorithms.Lean.Online.BinPacking

example {sizes : List ℝ} {B : ℕ} {a : ℕ → ℕ} (hfeas : FeasibleAssignment sizes B a) :
    nextFitBins sizes ≤ 2 * B :=
  nextFit_le_two_mul_of_feasible hfeas

-- `1/2, 3/5, 1/2`: every item overflows the open bin, so Next Fit opens three bins
example : nextFitBins [1 / 2, 3 / 5, 1 / 2] = 3 := by
  have h1 : ¬ (2 : ℝ)⁻¹ + 3 / 5 ≤ 1 := by norm_num
  have h2 : ¬ (3 / 5 : ℝ) + (2 : ℝ)⁻¹ ≤ 1 := by norm_num
  simp [nextFitBins, nextFitAux, h1, h2]

/-- Two bins suffice for `1/2, 3/5, 1/2`: the two halves in bin `0`, `3/5` in bin `1`. -/
private theorem feasible_two :
    FeasibleAssignment [1 / 2, 3 / 5, 1 / 2] 2 (fun i => if i = 1 then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · intro i hi
    by_cases h : i = 1 <;> simp [h]
  · intro b hb
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl
    · have hset : (Finset.range 3).filter (fun i => (if i = 1 then (1 : ℕ) else 0) = 0)
          = {0, 2} := by decide
      change (∑ i ∈ (Finset.range 3).filter (fun i => (if i = 1 then (1 : ℕ) else 0) = 0),
          ([1 / 2, 3 / 5, 1 / 2] : List ℝ).getD i 0) ≤ 1
      rw [hset, Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)]
      norm_num
    · have hset : (Finset.range 3).filter (fun i => (if i = 1 then (1 : ℕ) else 0) = 1)
          = {1} := by decide
      change (∑ i ∈ (Finset.range 3).filter (fun i => (if i = 1 then (1 : ℕ) else 0) = 1),
          ([1 / 2, 3 / 5, 1 / 2] : List ℝ).getD i 0) ≤ 1
      rw [hset, Finset.sum_singleton]
      norm_num

-- the bound on this instance: `3 ≤ 2 * 2`; Next Fit is not optimal here (`3 > 2`)
example : nextFitBins [1 / 2, 3 / 5, 1 / 2] ≤ 2 * 2 :=
  nextFit_le_two_mul_of_feasible feasible_two

end NextFit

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
