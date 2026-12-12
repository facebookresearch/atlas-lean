# Lessard and Wakeley's convergence of the two-locus ancestral graph in a subdivided population as the number of demes grows

In Wright's island model with many demes, the two-locus ancestral recombination graph separates into a fast scattering phase and a slow collecting phase described by an unstructured two-locus graph with effective rates.

Let $D \to \infty$ be the number of demes of size $N$ in Wright's island model with migration rate $m$, and consider two linked loci with recombination fraction $r$ and a sample of $n$ genes taken from distinct demes, with time measured in units of $2ND(1 + 1/(4Nm))$ generations or the corresponding collecting time scale.

**Theorem (Lessard and Wakeley, 2004).** As $D \to \infty$, the two-locus ancestral process of the sample converges to an unstructured two-locus ancestral recombination graph, in which pairs of lineages coalesce at rate $1$ and lineages carrying both loci split at an effective recombination rate determined by $r$, $N$, $m$ and $D$; for genes sampled within one deme, a preliminary scattering phase with explicit transition probabilities precedes it. In the limit, the correlation of coalescence times at the two loci is the unstructured two-locus value

$$
\operatorname{Corr}(T_A, T_B) = \frac{\rho_e + 18}{\rho_e^2 + 13\rho_e + 18}
$$

for two genes, evaluated at the effective recombination parameter $\rho_e$.

## Depends on

- [Covariance of coalescence times at two linked loci](../../../coalescent-theory/two-locus-coalescent/two-locus-cov.md)
- [Scattering and collecting phases of the many-demes coalescent](../../../coalescent-theory/structured-coalescent/many-demes-scattering-collecting-phases.md)

## Proof depends on

- [Rate matrix of the two-locus coalescent](../../../coalescent-theory/two-locus-coalescent/two-locus-rate.md)
- [Structured coalescent for n lineages with a general migration matrix](../../../coalescent-theory/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-locus ancestral process in the finite island model with recombination and migration.
2. Separation of time scales as $D \to \infty$ and the scattering-phase transition probabilities.
3. Convergence to the unstructured two-locus ancestral graph with effective parameters, and the resulting correlations.

## Sources

- [Lessard and Wakeley, *The two-locus ancestral graph in a subdivided population: convergence as the number of demes grows in the island model*, Journal of Mathematical Biology (2004)](https://doi.org/10.1007/s00285-003-0230-x)
