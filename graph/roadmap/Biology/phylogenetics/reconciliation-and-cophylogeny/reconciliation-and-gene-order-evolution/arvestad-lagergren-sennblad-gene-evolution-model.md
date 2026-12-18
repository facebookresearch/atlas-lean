# Arvestad-Lagergren-Sennblad gene evolution model probabilities

When a gene tree evolves inside a dated species tree by a linear birth-death process of duplications and losses, the probability of a gene tree topology, summed over all reconciliations, and the joint density of its duplication times can be computed exactly in polynomial time.

Let $S$ be a rooted binary species tree with fixed speciation times, and let gene lineages evolve independently along each species edge by a linear birth-death process with duplication rate $\lambda>0$ and loss rate $\mu>0$, splitting at speciations. Let $G$ be a rooted binary gene tree topology with leaves mapped to the leaves of $S$, and let $\Pr(G\mid S,\lambda,\mu)$ be the probability of observing $G$ after pruning lineages with no surviving descendants. A reconciliation $\gamma$ labels each internal vertex of $G$ as a speciation, placed at a speciation time of $S$, or a duplication, placed in the interior of a species edge.

**Theorem (Arvestad–Lagergren–Sennblad, 2009).** Under the hypotheses above, $\Pr(G\mid S,\lambda,\mu)$ is the sum over reconciliations $\gamma$ of probabilities $\Pr(G,\gamma\mid S,\lambda,\mu)$ that are products of explicit birth-death factors, and it can be computed by dynamic programming in time polynomial in the numbers of vertices of $G$ and $S$:

$$
\Pr(G\mid S,\lambda,\mu)=\sum_{\gamma}\Pr(G,\gamma\mid S,\lambda,\mu),\qquad \text{computable in time }\mathrm{poly}(\lvert G\rvert,\lvert S\rvert).
$$

For a dated gene tree, speciation vertices sit at the fixed species times while duplication times have a density with respect to Lebesgue measure on the species edges, so the dated quantity is a density with respect to this mixed measure; the source computes it by the same dynamic program. The factors come from the generating function of the linear birth-death process.

## Depends on

- [Optimality of the LCA reconciliation](../gene-tree-reconciliation-and-gene-duplication/lcareconciliation/lca-optimal.md)

## Proof depends on

- [Generating function of the birth–death process](../../../cancer-genomics/driver-mutations-in-a-two-type-branching-process/bd-gf.md)
- [Optimality of the LCA reconciliation](../gene-tree-reconciliation-and-gene-duplication/lcareconciliation/lca-optimal.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Birth-death process inside species tree edges and reduced reconciliations.
2. Closed-form birth-death probabilities for lineage counts.
3. Polynomial dynamic program for the gene-tree likelihood.

## Sources

- [L. Arvestad, J. Lagergren and B. Sennblad, *The gene evolution model and computing its associated probabilities*, Journal of the ACM (2009)](https://doi.org/10.1145/1502793.1502796)
