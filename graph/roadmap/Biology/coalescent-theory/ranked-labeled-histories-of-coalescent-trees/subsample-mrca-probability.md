# Probability that a subsample shares the sample MRCA

Let $m$ and $n$ be integers with $2 \le m \le n$. In a sample of $n$ genes, fix a subset $S$
of size $m$. Let the genealogy follow [random joining](random-joining.md). The event that $S$
and the whole sample have the same most recent common ancestor (MRCA) means that the genes of $S$ are still
[apart](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/pair-apart.md)
after $n-2$ mergers: neither of the two remaining lineages contains all of $S$.

This event has probability

$$\frac{(n+1)(m-1)}{(n-1)(m+1)} = p_{n,m},$$

where $p_{n,m}$ is the [probability that a fixed pair of genes lies in separate lineages](../site-frequency-spectrum/segregating-sites-and-pairwise-differences/pair-separate-prob.md)
when $m$ lineages remain. The probability is $1$ for $m = n$ and $(n+1)/(3(n-1))$ for $m = 2$.
For fixed $m$, it tends to $(m-1)/(m+1)$ as $n \to \infty$.

## Depends on

- [Random joining](random-joining.md)
- [Genes apart after a given number of mergers](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/pair-apart.md)
- [Probability that a pair lies in separate lineages](../site-frequency-spectrum/segregating-sites-and-pairwise-differences/pair-separate-prob.md)

## Proof depends on

- [The blocks after each merger form a partition](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/blocks-after-spec.md)
- [Expected number of blocks of size $i$ when two blocks remain](../site-frequency-spectrum/expected-site-frequency-spectrum/join-step-iterate-count.md)
- [Number of ranked labeled histories](card-ranked-history-mul-two-pow.md)
- [Probability of each ranked labeled history](random-joining-singleton.md)
- [Number of fixed-cardinality subsets](../../../SetTheory/finite-sets/card-powerset-card.md)
- [Marked items in a uniform random sample: all $m$ marked genes](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)
- [Hockey-stick convolution, case $q = 0$](../../../Combinatorics/binomial-coefficients/binomial-sums/chu-vandermonde-identity/sum-antidiagonal-choose-mul-choose.md)
- [Pair separation under random joining](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/integral-pair-apart-random-joining.md)

## Sources

- I. W. Saunders, S. Tavaré and G. A. Watterson, "On the genealogy of nested subsamples from a haploid population", Advances in Applied Probability 16 (1984), 471–491, <https://doi.org/10.2307/1427285>, Corollary 4 (p. 477), whose case $l = 1$ is this probability for a subsample of size $j = m$ of a sample of size $i = n$.
