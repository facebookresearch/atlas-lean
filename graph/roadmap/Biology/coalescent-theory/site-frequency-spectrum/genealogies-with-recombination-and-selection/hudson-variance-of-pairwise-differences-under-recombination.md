# Hudson's formula for the variance of pairwise differences under recombination

With recombination, the variance of the mean number of pairwise differences is Tajima's mutational term plus $\theta^2$ times an explicit average of two-locus covariances that decreases from Tajima's value to $0$.

Let $n \ge 2$, $\theta \gt 0$ and $\rho \ge 0$, and model a locus as $[0,1]$ under the neutral coalescent with pair coalescence rate $1$, mutation at rate $\theta/2$ per lineage per unit length and recombination at rate $\rho/2$ per lineage per unit length. Let $\pi$ be the mean number of pairwise differences in a sample of $n$ sequences, so $\mathbb E[\pi] = \theta$, and let $\bar T(x)$ be the average over the $\binom n2$ pairs of their coalescence times at position $x$. For $r \ge 0$ let $c_n(r) = \operatorname{Cov}(\bar T(0), \bar T(x))$ for two positions with $\rho|x| = r$.

**Theorem (Hudson, 1987).** $\operatorname{Var}(\pi) = \frac{n+1}{3(n-1)}\theta + \theta^2 G_n(\rho)$, where $G_n(0) = c_n(0)$, $G_n(\rho) = \frac{2}{\rho^2}\int_0^\rho(\rho - r)c_n(r)\,dr$ for $\rho \gt 0$, and

$$
c_n(r) = \frac{\binom n2(r+18) + 6\,n(n-1)(n-2) + 4\binom n2\binom{n-2}2}{\binom n2^{2}\,(r^2 + 13r + 18)}.
$$

The three terms come from pairs of pairs that coincide, share one sequence or are disjoint, with covariances $(r+18)$, $6$ and $4$ over $r^2 + 13r + 18$. At $r = 0$ this gives Tajima's value $c_n(0) = 2(n^2+n+3)/(9n(n-1))$; for $n = 2$ it is $1$, the variance of an $\mathrm{Exp}(1)$ pairwise coalescence time. $G_n$ is continuous on $[0,\infty)$ and decreases to $0$ as $\rho \to \infty$; equating the formula with an observed variance gives a moment estimator of $\rho$.

## Depends on

- [Variance of the mean number of pairwise differences](../segregating-sites-and-pairwise-differences/variance-mean-pair-diff.md)
- [Covariance of coalescence times at two linked loci](../../two-locus-coalescent/two-locus-cov.md)

## Proof depends on

- [Two-locus ancestral process for n sequences](../../two-locus-coalescent/two-locus-ancestral-process-for-n-sequences.md)
- [Rate matrix of the two-locus coalescent](../../two-locus-coalescent/two-locus-rate.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The neutral coalescent with recombination on $[0,1]$ and the decomposition of $\operatorname{Var}(\pi)$ into a Poisson term and the variance of $\int_0^1\bar T(x)\,dx$.
2. Two-locus covariances of coalescence times for pairs that coincide, overlap in one sequence or are disjoint, from the two-locus ancestral process.
3. Averaging over pairs of pairs, integration over pairs of positions, the continuous limit at $\rho = 0$, and the moment estimator.

## Sources

- [Hudson, *Estimating the recombination parameter of a finite population model without selection*, Genetical Research (1987)](https://doi.org/10.1017/S0016672300023776)
