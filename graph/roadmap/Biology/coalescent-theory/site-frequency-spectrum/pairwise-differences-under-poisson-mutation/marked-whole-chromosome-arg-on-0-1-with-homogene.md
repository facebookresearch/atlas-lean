# Marked whole-chromosome ARG on [0,1) with homogeneous recombination: construction

Fix $n \ge 1$ samples and $\rho \ge 0$. A state is a finite multiset of lineages. Each lineage is a whole chromosome $[0, 1)$ carrying marks: for each $x \in [0, 1)$, the subset of the $n$ samples to which it is ancestral at $x$, which as a function of $x$ is constant on the cells of a finite partition of $[0, 1)$ into half-open intervals. The initial state is $n$ lineages with singleton marks.

The dynamics are:

- each pair of lineages coalesces at rate $1$, and the marks of the two are united pointwise;
- each lineage recombines at rate $\rho/2$, at a breakpoint $b$ uniform on $[0, 1)$, and splits into two lineages, carrying its marks on $[0, b)$ and on $[b, 1)$. The cut is half-open, so the point $b$ goes to the right part.

The state space, of finite multisets of lineages whose marks are encoded by finite lists of interval endpoints and sample subsets, is a countable disjoint union of open subsets of Euclidean spaces, hence Polish. The process exists as a pure-jump Markov process on it: on the level where there are at most $K$ lineages it is the uniformization with clock rate $c = \binom{K}{2} + \rho K/2$, and these constructions are patched together as $K \to \infty$ using that [the dominating line-count chain](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md) does not explode.

General finite recombination measures, with atoms, are a separate target: [the continuum ARG with a general recombination measure](../../two-locus-coalescent/continuum-arg-with-a-general-finite-recombinatio.md).

## Depends on

- [The law of a uniform random variable](../../../../Probability/distributions/uniform-laws-relative-to-a-reference-measure/the-law-of-a-uniform-random-variable.md)
- [Polish spaces](../../../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [The ancestral line count with recombination is positive recurrent](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md)

## Proof depends on

- [Polishness of $G_\delta$ subsets of Polish spaces](../../../../Topology/descriptive-set-theory/polish-subspaces-and-embeddings-into-the-hilbert-cube/g-delta-subsets-of-polish-spaces-are-polish.md)
- [Lebesgue measure of a left-closed, right-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/left-closed-interval.md)
- [Measurability of vertical section measures](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/vertical-section-measures.md)
- [Markov kernels](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Markov chain construction theorem](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-construction.md)
- [Poisson process from exponential interarrivals](../../../../Probability/point-processes/poisson-processes/is-poisson-process-count.md)
- [Independent thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning-2.md)
- [Semigroup and generator of a Markov chain on a Poisson clock](../../../../Probability/markov-chains/construction-of-markov-chains/poissonized-markov-chain-semigroup.md)
- [Expected marked ring count at a stopping time](../../../../Probability/markov-chains/construction-of-markov-chains/expected-marked-jump-count-at-a-stopping-time.md)

## Expansion

1. A Polish encoding of the marked multisets as a countable disjoint union of open subsets of Euclidean spaces, with Borel coalescence and splitting maps. The half-open split must be jointly measurable in the lineage and the breakpoint $b$, even at an existing endpoint.
2. For each $K \ge n$, a uniformized Markov law up to the first time the lineage count exceeds $K$, allowing self-transitions, and the stopped clock-event count identity (Lévy system). This includes the zero-rate case $K = 1$, $\rho = 0$.
3. Consistency of the stopped state laws and their extension to a nonexplosive Markov process. Counting all lineages, even those with empty marks, must give the birth–death chain with downward rate $\binom{k}{2}$ and upward rate $\rho k/2$ at $k$, positive recurrent for $\rho > 0$ and absorbed at $1$ for $\rho = 0$.

## Sources

- R. C. Griffiths and P. Marjoram, An ancestral recombination graph, in *Progress in Population Genetics and Human Evolution*, IMA Vol. Math. Appl. 87, Springer (1997), 257–270, <https://research.monash.edu/en/publications/an-ancestral-recombination-graph/> (the ancestral recombination graph).
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, Chapter 3 (the coalescent with recombination).
