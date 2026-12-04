# Half of the expected item contributions are balanced prices

Let $F$ be a product distribution over profiles of [XOS valuations](xos-valuations-and-additive-representatives.md), and define prices from the [item welfare contributions](item-welfare-contributions.md) by

$$
p_j = \tfrac12\, \mathbb E_{v \sim F}\big[ \mathrm{SW}_j(v) \big].
$$

If $|p'_j - p_j| < \delta$ for every item $j$, then for every arrival order the [sequential posted-price mechanism](sequential-posted-price-mechanisms.md) with prices $p'$ has expected welfare at least

$$
\tfrac12\, \mathbb E_{v \sim F}\big[ \mathrm{SW}(\mathcal A(v)) \big] - m \delta.
$$

## Proof sketch

Welfare is revenue plus buyers' utilities, and revenue is $\sum_j p'_j \Pr[j \text{ sold}]$. The set of items sold before buyer $i$ arrives does not depend on $v_i$; so, drawing an independent copy $\tilde v_{-i}$ of the others, buyer $i$ could buy the unsold items of $X_i(v_i, \tilde v_{-i})$, and its utility is at least the sum over those items of $\mathrm{SW}_j(v_i, \tilde v_{-i}) - p'_j$ by the additive representative. Taking expectations, $(v_i, \tilde v_{-i})$ has the distribution of $v$, so total utility is at least $\sum_j \Pr[j \text{ unsold}] \, (2 p_j - p'_j)$ up to the price error, and adding revenue gives at least $\sum_j p_j - m \delta$.

## Depends on

- [XOS valuations and additive representatives](xos-valuations-and-additive-representatives.md)
- [Item welfare contributions](item-welfare-contributions.md)
- [Sequential posted-price mechanisms](sequential-posted-price-mechanisms.md)

## Proof depends on

None.

## Sources

- Michal Feldman, Nick Gravin and Brendan Lucier, "Combinatorial Auctions via Posted Prices", Proceedings of the 26th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2015), 123–135, doi:10.1137/1.9781611973730.10, Section 3, Lemma 3.1 and its proof (p. 128).
