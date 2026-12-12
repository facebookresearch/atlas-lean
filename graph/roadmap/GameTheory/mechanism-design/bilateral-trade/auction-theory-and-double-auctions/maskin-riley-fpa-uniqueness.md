# Uniqueness in asymmetric sealed high-bid auctions

With independent private values whose distributions have bounded support and an atom at the lower endpoint, the asymmetric first-price auction without a positive reserve has exactly one equilibrium outcome in which nobody bids above her value: up to null sets of types, the bids in the active range, those that win with positive probability, are determined, while losing bids are not. With three or more bidders this needs a common upper endpoint of the supports.

**Setting.** Consider the [asymmetric first-price auction](asymmetric-first-price-auction-model.md) with $n\geq2$ risk-neutral bidders and private values. Bidder $i$'s value distribution $F_i$ has bounded support $[\underline v_i,\bar v_i]$ with an atom at the lower endpoint, $F_i(\underline v_i)>0$, and a continuous positive density on $(\underline v_i,\bar v_i]$. If $n\geq3$, assume in addition a common upper endpoint, $\bar v_i=\bar v$ for all $i$. Strategies may be mixed (distributional).

**Theorem (Maskin and Riley 2003).** In the sealed high-bid auction with no positive reserve, under the stated support assumptions and a twice continuously differentiable CDF on each support interval (with one-sided derivatives at its endpoints), there is a Bayes–Nash equilibrium in strategies that do not bid above the bidder's value, and any two of them agree on the active range of bids covered by the source: for almost every type of each bidder whose bid wins with positive probability the bids are the same. Nothing is claimed about bids that never win.

**Remarks.**

- The full strategies need not be unique. Let one bidder's value be $0$ with probability $1/4$ and otherwise uniform on $[0,1]$, and the other's be $4$ with probability $1/4$ and otherwise uniform on $[4,5]$. The strong bidder always bids $1$. The weak bidder can bid $v$, or $v^2$: both are equilibria without overbidding. For a strong type $v\geq4$ a bid $b<1$ wins with probability at most $1/4+3\sqrt b/4\leq(v-1)/(v-b)$, so lowering the bid does not pay.
- Maskin and Riley prove the result for preferences that are log-supermodular in value and bid; risk-neutral payoffs $v-b$ satisfy this for $b<v$. For $n\geq3$ they also allow common risk-averse preferences with non-increasing absolute risk aversion, provided bidders with the same value have the same preferences.
- Uniqueness justifies comparative statics and numerical computation of asymmetric first-price equilibria.

## Expansion

- Show that on the active range every equilibrium is in nondecreasing strategies, using the single-crossing property implied by log-supermodularity.
- Treat pooled bids and atoms of the bid distributions separately, with their own optimality and boundary conditions: in the first remark all types of the strong bidder bid $1$, so there is no inverse bid function at this bid. On the intervals of the active range where at least two bidders compete with strictly increasing, differentiable bids, describe any equilibrium by the system of differential equations for inverse bid functions, with the boundary behavior at the bottom fixed by the atoms at the lower endpoints.
- Show that two solutions that differ on such an interval and satisfy the boundary conditions would have to cross, and derive a contradiction from the differential equations at the crossing; the common upper endpoint closes this argument when $n\geq3$.

## Depends on

- [Asymmetric first-price auction](asymmetric-first-price-auction-model.md)

## Proof depends on

- [Asymmetric first-price auction](asymmetric-first-price-auction-model.md)

## Sources

- E. Maskin and J. Riley, Uniqueness of equilibrium in sealed high-bid auctions, Games and Economic Behavior 45(2) (2003) 395-409: [doi:10.1016/s0899-8256(03)00150-7](https://doi.org/10.1016/s0899-8256(03)00150-7).
