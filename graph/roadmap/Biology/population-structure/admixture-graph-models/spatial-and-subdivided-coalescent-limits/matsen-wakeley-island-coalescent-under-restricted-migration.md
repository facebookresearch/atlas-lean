# Matsen and Wakeley's convergence to the island-model coalescent under restricted migration

For migration along a sequence of symmetric graphs whose Diaconis-Stroock constants stay bounded, the coalescence time of two genes from different demes becomes exponential, as in the island model, when the number of demes grows.

Let $D \to \infty$ and consider $D$ demes of the same fixed size whose backward migration is a random walk on a connected vertex-transitive graph $G_D$ with $D$ vertices: each lineage jumps at a fixed rate $m \gt 0$ to a uniformly chosen neighbour, and two lineages in the same deme coalesce at a fixed rate $\lambda \gt 0$, as for a Moran model with fixed deme size; $m$ and $\lambda$ do not depend on $D$. The Diaconis-Stroock constant $\kappa_D$ of the walk is the maximum over edges $e$ of $Q(e)^{-1}\sum_{\gamma_{xy} \ni e}|\gamma_{xy}|\pi(x)\pi(y)$ for a choice of paths $\gamma_{xy}$ between all pairs of vertices, where $\pi$ is uniform and $Q(e)$ is the stationary flow through $e$; its reciprocal bounds the spectral gap from below. Let $T_D$ be the coalescence time of two genes sampled from two different demes.

**Theorem (Matsen and Wakeley, 2006).** If $\sup_D\kappa_D \lt \infty$, then as $D \to \infty$

$$
\frac{T_D}{\mathbb E[T_D]} \xrightarrow{\ d\ } \mathrm{Exp}(1),
$$

which is the pairwise coalescent of the unstructured island model. Circular and toroidal models with long-range but restricted migration have bounded Diaconis-Stroock constants, so the conclusion holds for them although a lineage cannot reach every deme in one migration. The theorem concerns a sample of size two from distinct demes; convergence of larger samples to Kingman's coalescent and its rate are investigated in the source by simulation.

## Depends on

- [Distribution of the pairwise coalescence time in the island model](../../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)
- [Coalescing random walks dual to the voter model on a finite graph](../../../coalescent-theory/structured-coalescent/coalescing-random-walks-dual-to-the-voter-moran.md)

## Proof depends on

- [Perron-Frobenius for primitive stochastic matrices](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/perron-frobenius-primitive.md)
- [Structured coalescent for n lineages with a general migration matrix](../../../coalescent-theory/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Structured coalescents with migration along a graph and the reduction of a pair to the random walk of their separation.
2. Random walks on vertex-transitive graphs, the Diaconis-Stroock path bound on the spectral gap, and fast mixing relative to the mean coalescence time of order $D$.
3. Separation of time scales: meeting of the two lineages takes time of order $D$, while mixing and each visit to a common deme take time of order one, and each meeting ends in coalescence with a fixed positive probability, so the coalescence time is a geometric sum of nearly exponential meeting times; verification of the bound for circular and toroidal long-range migration.

## Sources

- [Matsen and Wakeley, *Convergence to the Island-Model Coalescent Process in Populations With Restricted Migration*, Genetics (2006)](https://doi.org/10.1534/genetics.105.047597)
