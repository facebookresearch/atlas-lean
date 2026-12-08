# The minimum winning-bid distribution is a tight lower bound

In a [first-price auction with general information structures](first-price-auctions-with-general-information-structures.md) with a symmetric prior, let $\underline H$ be the [minimum winning-bid distribution](the-minimum-winning-bid-function.md).

1. For every information structure $\mathcal S$ and equilibrium $\sigma$, the winning-bid distribution first-order stochastically dominates $\underline H$: $H(b; \mathcal S, \sigma) \le \underline H(b)$ for all $b$.
2. There are an information structure and an efficient equilibrium whose winning-bid distribution equals $\underline H$.

## Proof sketch

By [the uniform upward incentive constraints](equilibria-satisfy-the-uniform-upward-incentive-constraints.md), the winning-bid distributions of any equilibrium are feasible for a relaxed program that maximizes $H(\hat b)$ subject only to those constraints. The relaxed program has a solution that can be taken symmetric, efficient, dependent on the values only through $\alpha(v)$, and monotone, so that the winning bid is a nondecreasing function $\beta$ of $\alpha(v)$ satisfying $\beta \ge \Lambda(\beta)$ for the operator

$$
\Lambda(\beta)(w) = \frac{1}{Q(w)} \int_{\underline w}^{w} \Big(\frac{N - 1}{N}x + \frac{1}{N}\beta(x)\Big)\,Q(dx).
$$

The operator is monotone and a contraction of modulus $1/N$ in the $L^1$ norm with fixed point $\underline\beta$, so iterating it from any feasible $\beta$ decreases to $\underline\beta$, which gives the first part; [the attaining information structure](an-information-structure-attaining-the-minimum-winning-bids.md) gives the second.

## Depends on

- [First-price auctions with general information structures](first-price-auctions-with-general-information-structures.md)
- [The minimum winning-bid function](the-minimum-winning-bid-function.md)

## Proof depends on

- [Equilibria satisfy the uniform upward incentive constraints](equilibria-satisfy-the-uniform-upward-incentive-constraints.md)
- [An information structure attaining the minimum winning bids](an-information-structure-attaining-the-minimum-winning-bids.md)

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "First-Price Auctions with General Information Structures: Implications for Bidding and Revenue", Econometrica 85(1) (2017), 107–143, doi:10.3982/ECTA13958, Section 4.1, Theorem 1 (p. 117); proof in Section 4.2 (Lemmas 2–7 and Proposition 1, pp. 119–123), Section 4.3 and Appendix A (pp. 135–142).
