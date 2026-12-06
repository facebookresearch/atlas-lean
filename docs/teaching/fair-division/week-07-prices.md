# Week 7: Efficiency with prices

**Goal.** Define a Walrasian equilibrium, write the configuration linear program and its dual, and prove two welfare bounds. Equilibrium welfare bounds every integral allocation for arbitrary real valuations. If bidders value the empty bundle nonnegatively, it also bounds every feasible fractional allocation. Use the fractional bound to rule out equilibrium in a concrete market.

**Prerequisites.** Weeks 1–2; weak LP duality; bundle valuations `vᵢ : 2^M → ℝ` from week 2.

This week is about efficiency, not envy. Prices certify welfare; they are not payments in the EF1 notions of weeks 4–6, which stay price-free.

## Definitions

Bidders `N`, items `M`, valuations `vᵢ(S)` for bundles `S ⊆ M`. Prices `p : M → ℝ` with `p(S) = ∑_{j ∈ S} p(j)`. A pair `(A, p)` is **Walrasian** when

1. the bundles `Aᵢ` are pairwise disjoint;
2. every price is nonnegative;
3. each bidder demands its bundle: `vᵢ(S) − p(S) ≤ vᵢ(Aᵢ) − p(Aᵢ)` for every `S`, the empty bundle included;
4. every item in no bundle has price `0` (market clearing).

The **configuration LP** maximizes `∑ᵢ ∑_S xᵢ,S vᵢ(S)` over `x ≥ 0` with `∑_S xᵢ,S ≤ 1` for each bidder and `∑ᵢ ∑_{S ∋ j} xᵢ,S ≤ 1` for each item. Its dual minimizes `∑ᵢ uᵢ + ∑ⱼ pⱼ` over `u, p ≥ 0` with `vᵢ(S) − p(S) ≤ uᵢ` for all `i, S`.

Source: Blumrosen and Nisan, *Combinatorial Auctions*, Algorithmic Game Theory (Cambridge, 2007), §11.3.1, equations (11.3)–(11.9), and §11.3.2, Definitions 11.11–11.12 and Theorem 11.13, pp. 276–278.

**Lean.** `configurationLP` (with `mem_primalFeasible_iff`, `mem_dualFeasible_iff`, `primalObjective_eq_welfare`, `dualObjective_eq`) and `IsWalrasian` in [`CombinatorialAuctionLP.lean`](../../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionLP.lean).

## Main result

**First welfare theorem, LP form (Theorem 11.13).** If `(A, p)` is Walrasian and `vᵢ(∅) ≥ 0` for every bidder, then `∑ᵢ vᵢ(Aᵢ)` is at least the objective of every primal-feasible `x`, so `A`'s integral point is LP optimal. The source assumes normalized valuations (`vᵢ(∅) = 0`) and monotonicity; the proof uses only `vᵢ(∅) ≥ 0`.

Lean theorems in [`WalrasianWelfare.lean`](../../../MathlibExt/GameTheory/MechanismDesign/WalrasianWelfare.lean): weak duality `primalObjective_le_dualObjective`; the theorem `IsWalrasian.primalObjective_le` (hypothesis `0 ≤ v i ∅`), its normalized form `IsWalrasian.primalObjective_le_of_normalized`, and `IsWalrasian.primalObjective_le_of_utility_nonneg`; LP optimality `IsWalrasian.isGreatest_primalObjective`; and the ordinary first welfare theorem against every allocation of disjoint bundles, `IsWalrasian.sum_le`, which needs no assumption on `vᵢ(∅)`.

**Proof.** Set `uᵢ = vᵢ(Aᵢ) − p(Aᵢ)`. Demand (3) says `vᵢ(S) − p(S) ≤ uᵢ` for every `S`; with `S = ∅` it gives `uᵢ ≥ vᵢ(∅) ≥ 0` (`IsWalrasian.le_utility`). With (2), `(u, p)` is dual feasible (`IsWalrasian.mem_dualFeasible`). Its objective is `∑ᵢ vᵢ(Aᵢ) − ∑ᵢ p(Aᵢ) + ∑ⱼ pⱼ`. By disjointness (1), `∑ᵢ p(Aᵢ)` is the total price of the sold items, and by clearing (4) the unsold items add nothing to `∑ⱼ pⱼ` (`IsWalrasian.sum_sum_price_eq`), so the objective is exactly `∑ᵢ vᵢ(Aᵢ)` (`IsWalrasian.dualObjective_eq_sum`). Weak duality finishes the proof. Each of the four conditions and the sign of `vᵢ(∅)` is used once; exercise 7.3 removes two of them.

## Exercises

Write bidders `P, Q` and items `a, b`. (The Lean tests index both by `Bool`: `P`, `a` are `false` and `Q`, `b` are `true`.)

**7.1 (warm-up).** Only item `a` matters: `v_P(S) = 3` and `v_Q(S) = 2` if `a ∈ S`, else `0`. Check that `A_P = {a}`, `A_Q = ∅`, `p_a = 5/2`, `p_b = 0` is Walrasian. Compute its welfare and a dual certificate. Then evaluate the fractional point with `x_Q,{b} = 1/2`, `x_Q,{a} = 1/4`, `x_P,{a} = 1/2`, `x_P,{a,b} = 1/4`, and a second one with `x_P,{a} = x_P,{a,b} = 1/2`.

**7.2 (application).** `P` values only the pair, `v_P({a, b}) = 3`; `Q` wants any one item, `v_Q(S) = 2` for every nonempty `S`. Find the best integral welfare, show that half of the pair for `P` and half of each single item for `Q` is LP feasible, compute its objective, and conclude that no Walrasian equilibrium exists.

**7.3 (challenge).** (a) In the market of 7.1, change the price of the unsold item `b` to `1`. Which condition fails? Then leave both items unsold at price `7/2` each: show that disjointness, nonnegative prices and demand hold, and compare the welfare with the first fractional point of 7.1. (b) One bidder values every subset of the two-item set, including the empty bundle, at `−1`. Show that the empty allocation at zero prices is Walrasian, that the LP bound fails, and that the ordinary welfare theorem still holds. Which step of the proof breaks in each part?

**Further exercise 7.4.** Bidder 1 is additive with value `2` per item; bidder 2 is unit-demand with `v₂(S) = 3` if `a ∈ S`, else `1` if `b ∈ S`, else `0`. Check that `A₁ = {b}`, `A₂ = {a}` with `p_a = 2`, `p_b = 1` is Walrasian and optimal.

**Further exercise 7.5.** Items `a, b, c`; bidder 1 wants `{a, b}`, bidder 2 `{b, c}`, bidder 3 `{a, c}`, each valuing any bundle containing its pair at `1` and others at `0`. Show the integral optimum is `1`, the LP optimum is `3/2`, and no Walrasian equilibrium exists.

## Worked solutions

**7.1.** Utilities `v(S) − p(S)`: for `P`, `{a}` and `{a, b}` give `3 − 5/2 = 1/2`, the others `0`; for `Q`, `{a}` and `{a, b}` give `2 − 5/2 = −1/2`, the others `0`. Each assigned bundle is a maximizer, the bundles are disjoint, prices are nonnegative, and the unsold `b` is free. Welfare `3`. Dual certificate `u = (1/2, 0)`, `p = (5/2, 0)`, objective `1/2 + 5/2 = 3`. First fractional point: `Q` has total weight `3/4`, `P` has `3/4`; item `a` carries `1/4 + 1/2 + 1/4 = 1` and item `b` carries `1/2 + 1/4 = 3/4`; objective `(1/4)·2 + (1/2)·3 + (1/4)·3 = 11/4 < 3`. Second point: `P` has weight `1`, item `a` carries `1`, objective `3`: an optimal fractional point that is not integral. Lean examples in the [`WalrasianWelfare` tests](../../../MathlibExtTest/GameTheory/MechanismDesign/WalrasianWelfare.lean): the equilibrium, the objective `11/4` and the bound `11/4 < 3`, the tight point, LP optimality and the optimal dual point; they also show that adding `1` to every value keeps the bound, since `v(∅) = 1 ≥ 0`.

**7.2.** Integral: either `P` gets the pair (`3`) or `Q` gets at most one item it values (`2`), so the optimum is `3`. Fractional: `x_P,{a,b} = 1/2`, `x_Q,{a} = x_Q,{b} = 1/2`. Bidder loads `1/2` and `1`; item `a` carries `1/2 + 1/2 = 1`, item `b` the same. Objective `(1/2)·3 + (1/2)·2 + (1/2)·2 = 7/2 > 3`. A Walrasian allocation would have welfare at least `7/2` by the theorem, but every allocation has welfare at most `3`. Lean example: the same test module proves the fractional point feasible with objective `7/2`, the integral bound, and `¬ ∃ A p, IsWalrasian gapVal A p`.

**7.3.** (a) With `p_b = 1` and `b` unsold, only market clearing fails. With both items unsold at `7/2`, each bidder's utility is `0` for `∅` and negative for every other bundle, so demand holds, as do disjointness and nonnegativity; clearing fails. Welfare `0 < 11/4`. In the proof, the dual objective counts the unsold items' prices, so it no longer equals the welfare. (b) The only bundle the bidder receives is `∅`, with utility `−1`, and every bundle has utility `−1 − p(S) = −1`, so demand holds; clearing holds since prices are `0`. Welfare `−1`, but the zero fractional point is feasible with objective `0`. In the proof, `u = −1 < 0`, so `(u, p)` is not dual feasible. The ordinary theorem `IsWalrasian.sum_le` still holds: every allocation has welfare `−1`. Lean examples: both parts are in the test module.

**7.4.** Bidder 1's utilities for `∅, {a}, {b}, {a, b}` are `0, 0, 1, 1`; bidder 2's are `0, 1, 0, 0`. Each assigned bundle is a maximizer; all items are sold. Welfare `5`, equal to the dual objective of `u = (1, 1)`, `p = (2, 1)`. The four integral allocations give `5, 4, 3, 3`. Checked by hand.

**7.5.** Any two wanted pairs share an item, so at most one bidder gets its pair: integral optimum `1`. Weight `1/2` on each bidder's pair loads every item exactly `1` and has objective `3/2`. Prices `1/2` on each item with `u = 0` are dual feasible (a bundle containing a pair costs at least `1`) with objective `3/2`, so `3/2` is the LP optimum. By the theorem no Walrasian equilibrium exists. Checked by hand.
