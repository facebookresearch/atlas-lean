# Continuum ARG with a general finite recombination measure

Let $\mu$ be a finite measure on $[0, 1)$, possibly with atoms, let $r = \mu([0, 1))$, and let $n \ge 2$. The *ancestral recombination graph with recombination measure $\mu$* is the Markov process whose states are the finite multisets of lineages, where a lineage is a chromosome $[0, 1)$ with a mark at each $x \in [0, 1)$, the subset of the $n$ samples to which it is ancestral at $x$, constant on the cells of a finite partition of $[0, 1)$ into half-open intervals $[a, b)$. It starts with $n$ lineages, the $i$th with the constant mark $\{i\}$, and

- each pair of lineages coalesces at rate $1$, and their marks are united pointwise;
- each lineage splits at rate $r/2$ at a breakpoint $b$ with law $\mu/r$ into two lineages, which carry its marks on $[0, b)$ and on $[b, 1)$; if $r = 0$, no lineage splits.

For $\mu = \rho\,dx$ this is [the graph with homogeneous recombination](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/marked-whole-chromosome-arg-on-0-1-with-homogene.md).

1. **Change of coordinates.** Let $r > 0$ and $G(x) = \mu([0, x])/r$ for $x \in [0, 1)$. Take the graph with the homogeneous intensity $r\,dx$, and replace every mark $m$ by the mark $x \mapsto m(G(x))$, where $m(1)$ is the value of $m$ on the last cell of its partition. The result is the ancestral recombination graph with recombination measure $\mu$. A breakpoint $u$ becomes the breakpoint $\min\{b \in [0, 1) : G(b) \ge u\}$.
2. **Finitely many loci.** Let $0 \le x_1 < \dots < x_k < 1$. Restrict the marks to these loci, delete the material at a locus when it belongs to all $n$ samples, and delete the lineages without material. The result is the reduced [coalescent with recombination on $k$ loci](coalescent-with-recombination-ancestral-material.md) with the breakpoint rates

    $$\rho_i = \mu((x_i, x_{i+1}]), \qquad 1 \le i < k.$$

3. **Two loci.** For $n = 2$ and loci $x < y$, the pair of coalescence times at $x$ and $y$ has the [two-locus law](two-locus-rate.md) with recombination rate $\mu((x, y])$, and its covariance is $f(\mu((x, y]))$ with $f(\rho) = (\rho + 18)/(\rho^2 + 13\rho + 18)$.

An atom of $\mu$ at $b$ counts for the loci $x < y$ exactly if $x < b \le y$, so the point $b$ belongs to the right part of a cut at $b$. For example, an atom at $\frac12$ does not separate the loci $\frac12$ and $\frac34$, and it separates $\frac14$ and $\frac12$.

## Depends on

- [Marked whole-chromosome ARG on [0,1) with homogeneous recombination: construction](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/marked-whole-chromosome-arg-on-0-1-with-homogene.md)
- [Coalescent with recombination: ancestral-material state space and generator](coalescent-with-recombination-ancestral-material.md)
- [Rate matrix of the two-locus coalescent](two-locus-rate.md)

## Proof depends on

- [The quantile function as a generalized inverse of the cdf](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md), for the point to which a breakpoint moves
- [Inverse transform sampling](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md), for its law $\mu/r$
- [Semigroup and generator of a Markov chain on a Poisson clock](../../../Probability/markov-chains/construction-of-markov-chains/poissonized-markov-chain-semigroup.md)
- [The ancestral line count with recombination is positive recurrent](lineage-count-birth-death-chain-rho-0-positive-r.md)
- [Covariance of the coalescence times, path form](covariance-coalescence-times.md)

## Expansion

A good expansion gives a page to the change of coordinates, which carries the construction of the homogeneous graph over to all finite measures, and one to the projection to finitely many loci, a function of the state whose jump rates depend only on its value.

## Related topics

- [Continuum ARG with homogeneous recombination: finite-locus marginals and two-point law](continuum-arg-homogeneous-rho-dx-finite-locus-ma.md): the case $\mu = \rho\,dx$.

## Sources

- R. C. Griffiths and P. Marjoram, An ancestral recombination graph, in *Progress in Population Genetics and Human Evolution*, IMA Vol. Math. Appl. 87, Springer (1997), 257–270, <https://research.monash.edu/en/publications/an-ancestral-recombination-graph/> (the ancestral recombination graph).
- The graph for a general measure is defined here, and the three statements are derived here.
