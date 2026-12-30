# Rate matrices of the coalescent in an allelic background with a frozen frequency path

Fix a piecewise continuous frequency path $x(t)$ of a selected allele $A$ on a time window on which $\delta \le x(t) \le 1 - \delta$ for some $\delta > 0$. On the states (assignment of the lineages to backgrounds $A$, $B$, partition of the sample) let $Q(t)$ have the rates, with $x = x(t)$: a lineage moves from $A$ to $B$ at rate $\frac{\theta_{BA}}{2}\frac{1-x}{x} + \frac{\rho}{2}(1-x)$ and from $B$ to $A$ at rate $\frac{\theta_{AB}}{2}\frac{x}{1-x} + \frac{\rho}{2}x$, and each pair in $A$ coalesces at rate $1/x$ and each pair in $B$ at rate $1/(1-x)$; these are the backward rates of the [coalescent in an allelic background with a given frequency path](coalescent-in-an-allelic-background-with-a-given.md). The matrices $Q(t)$ are rate matrices for each $t$: their off-diagonal entries are nonnegative and their rows sum to $0$. As functions of $t$ they are piecewise continuous, and their entries are bounded uniformly on the window by a constant depending only on $\delta$, the recombination rate $\rho$, the mutation rates $\theta$ and the sample size.

## Depends on

- [Partitions of a labelled sample](../../partition-valued-kingman-coalescent/sample-partition.md)
- [Merger of two blocks of a sample partition](../../partition-valued-kingman-coalescent/is-merge.md)
- [Rate matrices on finite state spaces](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)

## Proof depends on

- [Structured coalescent for n lineages with a general migration matrix](../../structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md)
- [The number of blocks of a sample partition, bounded by the sample size](../../partition-valued-kingman-coalescent/num-blocks.md)
- [The number of two-block mergers of the underlying partition](../../partition-valued-kingman-coalescent/card-is-merge.md)
- [The diagonal entry of a rate matrix as the negative total exit rate](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/diag-eq.md)
- [Continuity of addition, multiplication and negation on $\mathbb R$](../../../../Topology/topological-rings-fields/the-real-numbers-form-a-topological-ring/continuity-of-the-real-ring-operations.md)
- [Continuity of inversion away from zero in a topological division ring](../../../../Topology/topological-rings-fields/topological-division-rings/continuity-of-division-ring-operations.md)

## Expansion

1. Nonnegative off-diagonal entries and zero row sums for the matrix of background changes and same-background mergers.
2. The bounds $1/x(t) \le 1/\delta$ and $1/(1 - x(t)) \le 1/\delta$ on pair rates, and a uniform bound on all entries of $Q(t)$, including the negative total exit rates on the diagonal.
3. Piecewise continuity of the background-change rates, pair-coalescence rates and total exit rates on the same pieces as $x$.

## Sources

- N. L. Kaplan, T. Darden and R. R. Hudson, The coalescent process in models with selection, *Genetics* 120 (1988), 819–829 (background coalescent).
