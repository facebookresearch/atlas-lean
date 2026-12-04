# Random bids against a price distribution secure half the value

For every distribution $D$ of price vectors $p$ and every [subadditive valuation](simultaneous-item-auctions-and-the-bayesian-price-of-anarchy.md) $v$, there is a bid vector $b'$ with

$$
\mathbb E_{p \sim D}\big[ v(b', p) \big] - b'([m]) \ge \tfrac12\, v([m]) - \mathbb E_{p \sim D}\big[ p([m]) \big].
$$

## Proof sketch

Draw the bid $b$ from $D$ itself, independently of $p$. By symmetry $\mathbb E[v(b, p)] = \tfrac12 \mathbb E[v(b, p) + v(p, b)]$, and the two sets won by $b$ against $p$ and by $p$ against $b$ cover $[m]$, so subadditivity gives at least $\tfrac12 v([m])$; the expected bid total equals the expected price total. Some bid in the support achieves at least the average.

## Depends on

- [Simultaneous item auctions and the Bayesian price of anarchy](simultaneous-item-auctions-and-the-bayesian-price-of-anarchy.md)

## Proof depends on

None.

## Sources

- Michal Feldman, Hu Fu, Nick Gravin and Brendan Lucier, "Simultaneous Auctions are (almost) Efficient", Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 201–210, doi:10.1145/2488608.2488634, Section 3, Lemma 1 and its proof (pp. 204–205).
