# Asymmetric first-price auction

The asymmetric first-price auction is the sealed high-bid auction with independent private values drawn from bidder-specific distributions: the highest bid at or above the reserve wins and the winner pays her own bid.

**Setting.** There are $n\geq2$ risk-neutral bidders and one indivisible object whose value to the seller is normalized to $0$. Bidder $i$ privately observes her value $v_i$, drawn from a cumulative distribution function $F_i$ with support $[\underline v_i,\bar v_i]$, where $0\leq\underline v_i<\bar v_i<\infty$; values are independent across bidders. Unless an atom at $\underline v_i$ is explicitly allowed, $F_i$ has a density $f_i$ that is continuous on $[\underline v_i,\bar v_i]$ and positive on $(\underline v_i,\bar v_i)$. The reserve price is $r\geq0$.

**Definition (asymmetric first-price auction).** Each bidder submits a bid $b_i\geq0$. If $\max_j b_j<r$ the object is not sold. Otherwise it is awarded to a bidder in $\arg\max_j b_j$, chosen uniformly at random among tied highest bidders, and the winner pays her bid. Bidder $i$'s ex post payoff is $(v_i-b_i)\mathbf 1\{i\text{ wins}\}$. A pure strategy is a measurable map $\beta_i:[\underline v_i,\bar v_i]\to\mathbb R_{\geq0}$, and $(\beta_1,\dots,\beta_n)$ is a Bayes-Nash equilibrium if, for every $i$ and almost every $v_i$, the bid $\beta_i(v_i)$ maximizes bidder $i$'s interim expected payoff given $\beta_{-i}$. An equilibrium in increasing strategies is one in which each $\beta_i$ is strictly increasing on the set of values at which bidder $i$ bids at least $r$. Mixed strategies are distributional strategies.

**Conventions.** Bidder $s$ is stronger than bidder $w$ in the sense of conditional stochastic dominance if their supports share the lower endpoint and

$$ \frac{F_s(x)}{F_s(v)}\leq\frac{F_w(x)}{F_w(v)}\quad\text{for all }x<v\text{ in the common support with }F_s(v)>0,\ F_w(v)>0. $$

When all $F_i$ coincide the model is the symmetric first-price auction.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Maskin and J. Riley, Asymmetric Auctions, Review of Economic Studies 67(3) (2000) 413-438: [doi:10.1111/1467-937x.00137](https://doi.org/10.1111/1467-937x.00137).
