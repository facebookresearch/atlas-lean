# Equilibria satisfy the uniform upward incentive constraints

In a [first-price auction with general information structures](first-price-auctions-with-general-information-structures.md), for an information structure $\mathcal S$ and strategies $\sigma$ let $H_i(b \mid v)$ be the probability that bidder $i$ wins with a bid at most $b$ when the value profile is $v$, and $H(b \mid v) = \sum_i H_i(b \mid v)$. Every equilibrium under every information structure satisfies, for all bidders $i$ and bids $b \in B$,

$$
\int_{V^N} (v_i - b)\,H(b \mid v)\,\mu(dv) \le \int_{V^N} \int_0^b (v_i - x)\,H_i(dx \mid v)\,\mu(dv).
$$

## Proof sketch

The right side is bidder $i$'s surplus on the event that the winning bid is at most $b$. The left side is his surplus on that event from the uniform deviation that bids $\max\{x, b\}$ in place of the equilibrium bid $x$: the deviator wins at price $b$ whenever the equilibrium winning bid is below $b$, and wins exactly as in equilibrium when it is above $b$. Ties at $b$ are handled by deviating to bids slightly above $b$, since the winning-bid distribution has at most countably many atoms.

## Depends on

- [First-price auctions with general information structures](first-price-auctions-with-general-information-structures.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "First-Price Auctions with General Information Structures: Implications for Bidding and Revenue", Econometrica 85(1) (2017), 107–143, doi:10.3982/ECTA13958, Section 4.2, equations (9)–(11) and Lemma 1 (pp. 118–119); proof in Appendix A (pp. 135–136).
