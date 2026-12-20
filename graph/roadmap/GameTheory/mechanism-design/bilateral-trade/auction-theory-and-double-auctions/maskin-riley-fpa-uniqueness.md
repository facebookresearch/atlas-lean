# Uniqueness in asymmetric sealed high-bid auctions

With independent private values whose distributions have bounded support and an atom at the lower endpoint, the asymmetric first-price auction has exactly one equilibrium; with three or more bidders this needs a common upper endpoint of the supports.

**Setting.** Consider the [asymmetric first-price auction](asymmetric-first-price-auction-model.md) with $n\geq2$ risk-neutral bidders and private values. Bidder $i$'s value distribution $F_i$ has bounded support $[\underline v_i,\bar v_i]$ with an atom at the lower endpoint, $F_i(\underline v_i)>0$, and a continuous positive density on $(\underline v_i,\bar v_i]$. If $n\geq3$, assume in addition a common upper endpoint, $\bar v_i=\bar v$ for all $i$. Strategies may be mixed (distributional).

**Theorem (Maskin and Riley 2003).** In the sealed high-bid auction with no positive reserve, under the stated support assumptions and a twice continuously differentiable CDF on each support interval (with one-sided derivatives at its endpoints), there is a unique Bayes–Nash equilibrium in strategies that do not bid above the bidder's value, identifying strategies equal almost everywhere for the bidder's type distribution.

**Remarks.**

- Maskin and Riley prove the result for preferences that are log-supermodular in value and bid; risk-neutral payoffs $v-b$ satisfy this. For $n\geq3$ they also allow common risk-averse preferences with non-increasing absolute risk aversion, provided bidders with the same value have the same preferences.
- Uniqueness justifies comparative statics and numerical computation of asymmetric first-price equilibria.

## Expansion

- Show that every equilibrium is in nondecreasing strategies, using the single-crossing property implied by log-supermodularity.
- Describe any equilibrium by the system of differential equations for inverse bid functions, with the boundary behavior at the bottom fixed by the atoms at the lower endpoints.
- Show that two distinct solutions satisfying the boundary conditions would have to cross, and derive a contradiction from the differential equations at the crossing; the common upper endpoint closes this argument when $n\geq3$.

## Depends on

- [Asymmetric first-price auction](asymmetric-first-price-auction-model.md)

## Proof depends on

- [Asymmetric first-price auction](asymmetric-first-price-auction-model.md)

## Sources

- E. Maskin and J. Riley, Uniqueness of equilibrium in sealed high-bid auctions, Games and Economic Behavior 45(2) (2003) 395-409: [doi:10.1016/s0899-8256(03)00150-7](https://doi.org/10.1016/s0899-8256(03)00150-7).
