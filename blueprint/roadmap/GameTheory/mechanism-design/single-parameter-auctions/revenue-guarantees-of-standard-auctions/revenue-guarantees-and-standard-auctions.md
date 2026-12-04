# Revenue guarantees and standard auctions

Consider the setting of [first-price auctions with general information structures](../first-price-auctions-under-all-information-structures/first-price-auctions-with-general-information-structures.md) with a symmetric prior $\mu$ on values. A *mechanism* has measurable message sets $M_i$, allocation probabilities $q : M \to [0, 1]^N$ with $\sum_i q_i \le 1$ and non-negative transfers $t : M \to [0, \infty)^N$ to the seller; with an information structure it defines a Bayesian game, and revenue is the expected sum of transfers. A number $R$ is a *revenue guarantee* of a mechanism if its revenue is at least $R$ in every Bayes Nash equilibrium under every information structure whose marginal on values is $\mu$, and *the* revenue guarantee is the largest such number.

A mechanism is *standard* if messages are bids $m_i \in [0, \infty)$, a highest bidder receives the good, and it has a symmetric, strictly monotone pure-strategy equilibrium in the *independent private-values model* $\mathcal S^{\mathrm{IPV}}$ in which each bidder's signal is his value and the values are independent draws from $F = Q^{1/N}$, where $Q$ is the distribution of the average $\alpha(v)$ of the $N - 1$ lowest values. The *maximum signal model* $\mathcal S^*$ is [the information structure with independent signals drawn from $F$ whose highest signal equals $\alpha(v)$](../first-price-auctions-under-all-information-structures/an-information-structure-attaining-the-minimum-winning-bids.md), and

$$
R^{\mathrm{FPA}} = \mathbb E\big[s_{(2)}\big]
$$

is the expected second-highest of $N$ independent draws from $F$.

## Depends on

- [First-price auctions with general information structures](../first-price-auctions-under-all-information-structures/first-price-auctions-with-general-information-structures.md)
- [An information structure attaining the minimum winning bids](../first-price-auctions-under-all-information-structures/an-information-structure-attaining-the-minimum-winning-bids.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "Revenue Guarantee Equivalence", American Economic Review 109(5) (2019), 1911–1929, doi:10.1257/aer.20180773, Section I (pp. 1914–1915) and Section III.A–B, equations (2)–(4) (pp. 1919–1922).
