# Sampling probability for a specified tuple of parents

In a Cannings model of population size $N\ge 1$, label the parents by $[N]$, where $[m]=\{1,\dots,m\}$ for each positive integer $m$. Fix $b$ distinct children with $1\le b\le N$, indexed by $[b]$. Let $B_1,\dots,B_a$ be the blocks of a partition of $[b]$, listed in any order, and let $i_1,\dots,i_a$ be pairwise distinct elements of $[N]$. Write $\nu_i$ for the offspring count of parent $i$, and set $(x)_k=\prod_{r=0}^{k-1}(x-r)$ for nonnegative integers $x$ and positive integers $k$. The probability that every child indexed by $B_j$ has parent $i_j$, for every $1\le j\le a$, is

$$\frac{\mathbb E\!\left[\prod_{j=1}^{a}(\nu_{i_j})_{|B_j|}\right]}{(N)_b}.$$

The expectation is over the one-generation reproduction law.

## Depends on

- [Cannings model of a haploid population](cannings-model.md)
- [Offspring numbers of a parent map](offspring.md)
- [Probability of an event for the parents of a sample](sample-prob.md)
- [Expectation under a Cannings model](expect.md)

## Proof depends on

- [Exchangeability of samples](sum-law-comp-emb.md)

## Sources

- M. Möhle and S. Sagitov, "A classification of coalescent processes for haploid exchangeable population models", Ann. Probab. 29 (2001), 1547–1562, doi:10.1214/aop/1015345761, Section 1, equation (3), p. 1548 (contribution of one ordered tuple).
