/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.BinPacking
public import CSLibExt.Algorithms.Lean.Online.ListUpdateCompetitive
public import CSLibExt.Algorithms.Lean.Online.MatchingLowerBound
public import CSLibExt.Algorithms.Lean.Online.PagingCompetitive
public import CSLibExt.Algorithms.Lean.Online.PagingSourceEndpoint
public import CSLibExt.Algorithms.Lean.Online.SkiRentalCompetitive

/-!
# Online algorithms: classic competitive results

This file lists the competitive results for ski rental, list update, paging, online bipartite
matching and Next Fit bin packing, with the hypotheses each one takes; importing it imports all
of them. LRU paging as an instance of the competitive framework is in
`CSLibExt/Algorithms/Lean/Online/PagingCompetitive.lean`, which this file imports: the problem
`pagingProblem`, the strategy `lruStrategy`, and the theorem that this strategy is
`(k, k)`-competitive for a cache of `k ≥ 1` pages against the furthest-in-future optimum.

## The framework

`CSLibExt.Algorithms.Lean.Online.CompetitiveFramework`: an `OnlineProblem Req Ans` fixes the
legal request sequences, the feasible request/answer traces and a nonnegative cost; a
`Strategy Req Ans` answers each request from the requests so far, `run A σ` is its trace and
`algCost P A σ` its cost; `optCost P σ` is the infimum, in `ENNReal`, of the costs of the feasible
traces that serve `σ`. `Competitive P A c b` says that `0 ≤ c`, `0 ≤ b`, the strategy is feasible
on every legal input (`StrategyFeasible P A`) and `ALG ≤ c * OPT + b` on every legal input;
`StrictCompetitive P A c` is the case `b = 0`. `StrictLowerBound P c` says that every feasible
strategy and every `0 ≤ c' < c` have a legal input with `c' * OPT < ALG`, and
`AdditiveLowerBound P c` the same with `c' * OPT + b < ALG` for every `0 ≤ b`. Maximization
problems use the separate predicate `ProfitCompetitive`.

## Ski rental

`Cslib.Algorithms.Lean.Online.SkiRental`: buying costs `B` and renting `1` a day; a strategy buys
on day `t` (`some t`) or never (`none`), `cost B s d` is its cost on a season of `d` days,
`opt B d = min d B`, and `breakEven B` buys on day `B`. Let `hB : 1 ≤ B`.

* `cost_breakEven_le hB d`: `B * cost B (breakEven B) d ≤ (2 * B - 1) * opt B d`.
* `exists_pos_cost_ge hB s`: every strategy `s` has a season `d` with `0 < d` and
  `(2 * B - 1) * opt B d ≤ B * cost B s d`.

In the framework (`skiProblem B`, `skiStrategy s`), `breakEven_competitive hB` is
`Competitive (skiProblem B) (skiStrategy (breakEven B)) ((2 * B - 1) / B) 0`, and
`ski_strictLowerBound hB` is `StrictLowerBound (skiProblem B) ((2 * B - 1) / B)`. No positive
additive lower bound holds (`not_additiveLowerBound_ski hB cstar hc`, with `hc : 0 < cstar`):
buying on day `B` costs at most `2 * B - 1` on every season (`breakEven_additive_zero hB`).

## List update

`Cslib.Algorithms.Lean.Online.ListUpdate`: accessing an item costs its position in the list
(`accessCost`); move-to-front (`mtfCost M σ`, from the list `M`) moves each accessed item to the
front for free; an offline algorithm with lists `L t` and free-move targets `J t` pays its access
costs, may first move the accessed item forward to index `J t` for free, and then pays one for
each pair of items whose order it changes to reach `L (t + 1)` (`offlineCostFree L J σ`; without
free moves, `offlineCost L σ`). Let `hnd : M.Nodup` and `hσ : ∀ x ∈ σ, x ∈ M`.

* `mtfCost_le_free σ hnd L J hL h0 hσ`, with `hL : ∀ t, (L t).Perm M` and `h0 : L 0 = M`:
  `mtfCost M σ + σ.length ≤ 2 * offlineCostFree L J σ`.
* `not_competitive hnd hM A h`, with `hM : M ≠ []` and
  `h : c * (M.length + 1) < 2 * M.length * d`: every deterministic online algorithm `A` has a
  request sequence `σ` of items of `M` and offline lists `L` with `L 0 = M`, each a permutation of
  `M`, such that `c * offlineCost L σ + d * b < d * A.cost A.init σ`.

In the framework (`listUpdateProblem M`, `mtfStrategy M`), `mtf_strictCompetitive hnd` is
`StrictCompetitive (listUpdateProblem M) (mtfStrategy M) 2`, and
`listUpdate_additiveLowerBound hnd hM` is
`AdditiveLowerBound (listUpdateProblem M) (2 * M.length / (M.length + 1))`. Sleator and Tarjan's
exact inequality, which counts paid and free exchanges separately, is not stated here.
`mtfCost_add_inv_le_free` is the potential form of the weaker bound `mtfCost_le_free`, in which
paid exchanges are counted twice and no free-exchange term appears.

## Paging

`Cslib.Algorithms.Lean.Online.PagingSourceEndpoint`: the cache system `cacheLTS k` allows a hit on
a cached page, a miss without eviction when the cache holds fewer than `k` pages (or `k = 0`),
and a miss that evicts a cached page from a full cache; `misses` counts the misses of a trace,
`furthestInFuture k σ c₀` is the furthest-in-future manager and `lruTrace k c σ` the trace of
LRU. A legal cache lists distinct pages, at most `k` of them.

* `offline_optimum k hnd hck σ`, for a legal cache `c₀` (`hnd : c₀.Nodup`,
  `hck : c₀.length ≤ k`): the trace of the furthest-in-future manager from `c₀` is legal and
  serves exactly `σ`, and every legal trace from `c₀` that serves exactly `σ` misses at least as
  often.
* `lru_competitive hk hc hck hnd hck₀ σ`, with `hk : 1 ≤ k` and legal caches `c` (for LRU) and
  `c₀` (for the optimum), chosen independently: LRU's trace from `c` is legal, serves exactly `σ`
  and has at most `k * misses (furthestInFuture k σ c₀).1 + k` misses.
* `fifo_competitive hk hc hck hnd hck₀ σ`: the same bound for FIFO.
* `deterministic_lower_bound hk A q hc b`, for a deterministic online pager `A` with cache size
  `k` on the pages `Fin (k + 1)`, started in any state `q`, and natural numbers with
  `hc : c < k * d`: some `σ` has `c * misses (furthestInFuture k σ []).1 + b < d * A.misses q σ`.
  `legal_lower_bound` is the same for a pager whose steps are legal transitions, on its trace.
* `capacity_one hck σ`, with `hck : c.length ≤ 1`: LRU, FIFO and the optimum started from `c`
  miss equally often.

## Online bipartite matching

`Cslib.Algorithms.Lean.Online.BipartiteMatching`: for a bipartite graph
`adj : Fin a → List (Fin b)`, `greedyAll adj` matches the right vertices, in the order
`0, …, b - 1`, each to its first free left neighbour, or leaves it unmatched if none is
free; `pairs` lists the matched pairs and `IsMatching adj M` says that `M` is a matching.

* `isMatching_greedyAll adj`: `IsMatching adj (pairs (greedyAll adj))`.
* `card_le_two_mul_greedyAll adj hM`, with `hM : IsMatching adj M`:
  `M.card ≤ 2 * (pairs (greedyAll adj)).card`; `card_maxMatching_le adj` is the case of the
  maximum matching `maxMatching adj`.

`Cslib.Algorithms.Lean.Online.MatchingLowerBound` lets the right vertices arrive in any order,
each with its list of left neighbours: `card_le_two_mul_matched_greedyMatcher hM` is the same
bound for greedy on the arrivals' graph `toAdj σ`, `greedy_tight n` gives `2 n` arrivals with a
perfect matching on which greedy matches exactly half of it, and
`not_competitive_of_lt n hcd hb A`, with `hcd : d < 2 * c` and `hb : b < n`, shows that every
deterministic online matcher `A` with `2 * n` left vertices (`A : OnlineMatcher (2 * n)`), run
from the empty history with no used vertices, has arrivals with a perfect matching `m` and
`d * ALG + b < c * m.length`.

## Next Fit bin packing

`Cslib.Algorithms.Lean.Online.BinPacking`: `nextFitBins sizes` is the number of unit bins Next Fit
opens on the item sizes `sizes`, and `FeasibleAssignment sizes B a` says that every size lies in
`[0, 1]` and that `a` puts every item in one of `B` bins, each of total size at most `1`.

* `nextFit_le_two_mul_of_feasible hfeas`, with `hfeas : FeasibleAssignment sizes B a`:
  `nextFitBins sizes ≤ 2 * B`.

## Cost model

The results here state competitive ratios, not running time. Each cost is the provider's own: the
money paid (ski rental), the access and paid-exchange costs (list update), the number of misses
(paging), the number of matched pairs (matching) and the number of bins (Next Fit).

## References

* D. D. Sleator and R. E. Tarjan, Amortized efficiency of list update and paging rules,
  *Communications of the ACM* 28(2), 1985: Theorem 1 (move-to-front, page 204); Section 4,
  page 207: longest forward distance (MIN) minimizes the number of page faults, Theorem 5 (no
  on-line algorithm beats the ratio `n_A / (n_A - n_MIN + 1)`) and Theorem 6
  (`F_LRU ≤ (n_LRU / (n_LRU - n_MIN + 1)) F_MIN + n_MIN`); page 208: the additive term reflects
  different initial fast memories, and Theorem 6 holds for FIFO.
* A. Gupta, *Advanced Algorithms*, notes for CMU 15-850, Fall 2020: Section 26.1.2 (the
  competitive ratio, page 276); Section 26.2.1, Lemma 26.1 (the deterministic ratio `2 - 1/B` of
  ski rental, page 278); Section 26.3, Lemma 26.2 (no deterministic paging algorithm is better
  than `k`-competitive, page 281); Section 7.1 (a maximal matching has at least half as many
  edges as a maximum one, page 66); Section 24.5.1 (Next Fit uses at most twice the optimal
  number of bins, page 259).
-/
