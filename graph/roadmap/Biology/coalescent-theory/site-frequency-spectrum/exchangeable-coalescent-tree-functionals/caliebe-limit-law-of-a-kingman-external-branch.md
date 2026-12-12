# Caliebe-Neininger-Krawczak-Rosler limit law of an external branch length in Kingman's coalescent

In Kingman's coalescent, the length of the external branch of a fixed leaf is of order $1/n$, and $n$ times this length converges to the law with density $8/(2+x)^3$.

Let $n \ge 2$, let $\Pi^{(n)}$ be Kingman's $n$-coalescent with pair coalescence rate $1$, and let $T_n$ be the length of the external branch ending at leaf $1$, that is, the time at which the singleton block $\{1\}$ first merges with another block.

**Theorem (Caliebe, Neininger, Krawczak and Rösler, 2007).** As $n \to \infty$, $nT_n$ converges in distribution to a random variable $T$ with density

$$
f_T(x) = \frac{8}{(2+x)^3}, \qquad x \gt 0.
$$

By exchangeability the same limit holds for the external branch of a uniformly chosen leaf. The limit law has finite mean $\mathbb E[T] = 2$ and infinite variance.

## Depends on

- [External Length](../../coalescents/external-length.md)
- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)

## Proof depends on

- [Rate matrix of Kingman's partition-valued coalescent](../../partition-valued-kingman-coalescent/partition-rate.md)
- [Generator of Kingman's block-counting process](../../ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kingman's coalescent and the first time a given singleton merges.
2. Distributional recursion for $T_n$ obtained by conditioning on whether leaf $1$ takes part in the first coalescence.
3. Convergence of $nT_n$ by a contraction or moment argument and identification of the density $8/(2+x)^3$.

## Sources

- [Caliebe, Neininger, Krawczak and Rösler, *On the length distribution of external branches in coalescence trees: Genetic diversity within species*, Theoretical Population Biology (2007)](https://doi.org/10.1016/j.tpb.2007.05.003)
