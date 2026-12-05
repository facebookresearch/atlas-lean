# Price adjustment, indivisibles and capstone

[Course home](README.md) · [Proof index](proofs.md)

## Week 12. Gross substitutes and bracketed price adjustment

**Learning objectives**

1. State gross substitutes (GS) and weak gross substitutes (WGS) exactly, on positive prices, and show GS ⇒ WGS but not conversely.
2. Turn the scalar bisection theorem into a two-good market-clearing theorem with an explicit error bound.
3. Know what this does **not** give: general multi-good tâtonnement convergence, uniqueness under WGS, and fixed-step convergence from existence alone.

**Prerequisite declarations:** `IsWeakGrossSubstitutes`, `IsGrossSubstitutes`, `MetaMathlibExt.IsBisectionSequence`. See [proofs and exercise modules](proofs.md).

**Reading:** AGT ch. 6 (Codenotti and Varadarajan), §6.1.4, for gross substitutes; O Proposition 10.2, for two-good existence; B&V §4.2.5, Algorithm 4.1, for comparison with a feasibility oracle. The numerical result used here is the sign-based [bisection theorem](../../../MathlibExt/Analysis/Calculus/Bisection.lean).

*Definitions* (aggregate excess demand `z` on strictly positive prices). **WGS**: for all `p, p′ > 0` with `p ≤ p′` and every good `i` with `p′ᵢ = pᵢ`, `zᵢ(p′) ≥ zᵢ(p)`. **GS**: the same with strict inequality whenever `p′ ≠ p`. Raising other goods' prices weakly (strictly) raises demand for a good whose price is unchanged. GS ⇒ WGS immediately. The converse fails with at least two goods: `z ≡ 0` is WGS but not GS, and every positive price clears. This is why the uniqueness remark following the WGS definition in AGT §6.1.4 needs more than WGS alone. Aggregation: weak inequalities add; if all are weak and at least one is strict, the aggregate is strict.

*Two-good bisection theorem.* Fix good 2 as numeraire, `p = (q, 1)`, and let `0 < a ≤ b`. Suppose `q ↦ Z₁(q)` is continuous on `[a, b]` with `Z₁(a) ≥ 0 ≥ Z₁(b)`, demands are optimal selections, and budgets are exhausted. Let `f = −Z₁`. Then `f(a) ≤ 0 ≤ f(b)`, and for **every** bisection sequence `(u, v)` of `f` from `a` to `b`, `bisection_approximate_root_with_rate` gives `c ∈ [a, b]` with `Z₁(c) = 0`, midpoints `(uₙ + vₙ)/2 → c`, and `|(uₙ + vₙ)/2 − c| ≤ (b − a)/2^(n+1)`. Walras' law (Week 4) gives `Z₂(c) = 0`: **both** markets clear at `(c, 1)`. Turning this into `IsWalrasianEquilibrium` uses optimality and nonnegativity of the selections, as in the Week 6 bridge.

The oracle is a **sign oracle**: each step needs only the sign of `Z₁` at the midpoint. B&V §4.2.5 bisects using a *feasibility* oracle for a quasiconvex problem; the two must not be conflated.

### Problems and worked solutions

**Compute** what happens to demand for good 1 when its price stays 1 and the other rises from 1 to 2 for an equal-share consumer endowed with (1,1). **Run the search:** two consumers with product utility own (1,0),(0,1); take [1/2,2]. **Change price units:** now endow each consumer with (1,1), keep product utility, and compare their demands at (1,1) and (2,2). What goes wrong if the first price is used instead of the price ratio? **Break a stronger convergence claim.**

Wealth rises from 2 to 3, so demand for good 1 rises from 1 to 3/2. In the search problem, Z₁(q)=1/(2q)−1/2; it changes sign on the bracket and vanishes at 1. Budget exhaustion implies both goods clear there. Every allowed bisection midpoint is within (3/2)/2^(n+1) of 1. For two consumers each endowed with (1,1), compare the nominal quote (2,2) with (1,1): the ratio is 1 in both cases, so the induced demand of each consumer is (1,1). Substituting the *first coordinate* 2 for the ratio would incorrectly return (3/4,3/2). With zero excess, weak substitutes holds and both endpoints 1 and 3 of a different bracket are possible limits. Finally, in the budget-balanced **demand-form** example Z₁(q)=1−q, the fixed step of size 2 gives q↦2−q. Starting at 1/2 it alternates forever with 3/2. This is not a claim about nonconvergence of the bisection rule or all utility-maximizing markets.


## Week 13. Indivisible goods: a comparison, not a second auctions or matching course

**Learning objectives**

1. Read `IsWalrasian v A p`: disjoint bundles, nonnegative item prices, each bidder's bundle maximizes `v i S − ∑_{j∈S} p j` over **all** bundles including `∅`, and unallocated items cost zero.
2. Compute an equilibrium for a single item.
3. Prove that complements can destroy existence.

**Prerequisite declarations:** `CombinatorialAuction.IsWalrasian`. See [proofs and exercise modules](proofs.md).

**Reading:** Blumrosen & Nisan, “Combinatorial Auctions,” AGT ch. 11, §11.3.2, Definitions 11.11–11.12 (p. 277) and Example 11.14 (p. 278). The two-item counterexample below is Example 11.14; bidder A is Bob and bidder B is Alice in the chapter.

Finite bidders demand subsets of indivisible items to maximize value minus the sum of their item prices. An allocation is disjoint, and an unassigned item must have price zero. A bidder can always choose the empty set. Unlike divisible exchange, there is no fractional reallocation of an item to clear the market. Use the canonical `CombinatorialAuction.IsWalrasian` predicate; the general configuration-LP integrality theorem belongs to the auctions course, not this comparison.

### Problems and worked solutions

**Support an assignment.** One indivisible item, bidder values 2 and 1/2, price 1. **Distinguish** having a demanded bundle from having the sale clear. **Counterexample:** two items; bidder A values only the pair at 3, B values any nonempty bundle at 2.

In the one-item market the winner nets 1 and the loser prefers zero to −1/2. For the pair, first suppose A gets both. Keeping B empty needs each price at least 2, while A needs the pair to cost at most 3. If each gets one, A needs the other item to cost at least 3 to avoid demanding the pair, but B needs their own price at most 2. If B holds the pair, dropping either item changes no value, forcing both prices to zero. If an item is unassigned it must be free; B cannot strictly pay for an interchangeable item while a free one is available, and A wants the pair when both are free. The remaining case where only A receives one item also fails: B can take the unassigned item for free. These cases, including the empty assignment, are checked against the finite quasilinear predicate.


## Week 14. Capstone: a complete equilibrium from imported declarations

**Learning objectives**

1. Characterize the **whole** demand set of `√(xy)` at positive prices and nonnegative wealth, not just exhibit one optimizer.
2. Compute both agents' demands, find all clearing prices, and verify `IsWalrasianEquilibrium` for the actual preference-form structure.
3. Handle normalization, a non-clearing price, a zero price, and zero wealth.

**Prerequisite declarations:** `Consumer.cobbDouglasDemand`, `Consumer.isMarshallianDemand_cobbDouglas`, `ExchangeEconomy.isWalrasianEquilibrium_smul_iff`. See [proofs and exercise modules](proofs.md).

**Reading:** O Example 10.3 and Example 5.7, with the order-equivalent utility `√(xy)`; the Cobb–Douglas file cites Varian ch. 5 and MWG ch. 3.

Take `u(x, y) = √(xy) = cobbDouglas (1/2) (x, y)` on `x, y ≥ 0`. It is order-equivalent to `xy` (and to `log x + log y` on the interior).

*Whole demand set.* For `a, b > 0` and `w ≥ 0`, the demand set is exactly `{(w/(2a), w/(2b))}`.
*Proof.* The bundle `x* = (w/(2a), w/(2b))` is affordable with `u(x*)² = w²/(4ab)`. Let `(x, y)` be any maximizer. Then `xy ≥ w²/(4ab)`, and since `ax + by ≤ w`, AM–GM gives `4ab·xy ≤ (ax + by)² ≤ w²`. So equality holds throughout: `ax = by` and `ax + by = w`, hence `(x, y) = x*`. For `w = 0` this gives `{(0,0)}`, consistent with `B(p, 0) = {0}`. The argument uses neither LNS nor strict quasiconcavity.

*Economy.* Agent 1 has `e₁ = (2, 0)` and agent 2 has `e₂ = (0, 2)`, both with utility `√(xy)`. At `p = (a, b) > 0`, wealths are `2a` and `2b`, and demands are `(1, a/b)` and `(b/a, 1)`.

*Clearing.* Good 1 clears iff `1 + b/a = 2`; good 2 clears iff `a/b + 1 = 2`. Each holds iff `a = b`.

*No zero price.* If `b = 0 < a`, agent 1 has wealth `2a > 0`, and `(1, n)` is affordable with `u = √n → ∞`, so agent 1 has no demand. If `a = 0 < b`, agent 2 is symmetric. `p = 0` is excluded by `p ≠ 0`.

*Theorem.* `E.IsWalrasianEquilibrium p x` iff `p = t(1,1)` for some `t > 0` and `x₁ = x₂ = (1, 1)`.
(⇐) For `p = (1,1)`: `p ≥ 0` and `p ≠ 0`; the allocation is nonnegative with `∑ x = (2,2) = ∑ e`; both goods clear; each `xᵢ` is the unique demand at wealth 2. Then apply `isWalrasianEquilibrium_smul_iff`.
(⇒) A zero coordinate is impossible, as shown above. With both prices positive, each `xᵢ` must be the unique demand, and clearing of positively priced goods forces `a = b`.

### Problems and worked solutions

**Compute and compare.** Quote prices in units of good 2 and on the sum-one simplex. Then try (2,1). **Prove** that no other price ray clears, without imposing equal consumption. **Boundary:** test (0,3), (4,0), and a zero-income consumer at positive prices.

At (1,1) and (1/2,1/2) both agents consume (1,1). At (2,1) their choices are (1,2) and (1/2,1), so total demand (3/2,3) does not equal supply (2,2). The demand characterization in the lesson applied to arbitrary clearing demands gives a=b, not just one successful quote. On either boundary ray the owner of the priced good can find a strictly preferred bundle within their endowment budget. It need not cost the same as the proposed bundle. At zero income and positive prices the unique affordable nonnegative bundle is zero. [Run the importing client](capstone.md) to reproduce the characterization, the normalized witness and the negative control.
