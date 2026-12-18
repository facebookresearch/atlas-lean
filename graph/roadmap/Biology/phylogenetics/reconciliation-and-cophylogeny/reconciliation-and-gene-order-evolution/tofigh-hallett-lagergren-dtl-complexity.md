# Tofigh-Hallett-Lagergren complexity of duplication-transfer reconciliation

Reconciling a gene tree with a species tree under duplications, transfers and losses is polynomial when transfers need not be time-consistent, but becomes NP-hard once the scenario is required to be acyclic, that is, realizable by a single timeline.

Let $G$ and $S$ be rooted binary trees and $\sigma$ a map from the leaves of $G$ to the leaves of $S$. A DTL scenario maps the vertices of $G$ to vertices of $S$, labels internal vertices of $G$ as speciations, duplications or transfers (a transfer also naming a recipient lineage), and is acyclic if the ancestry constraints and transfer constraints admit a common linear time order. Fix costs $\delta,\tau>0$ for duplications and transfers.

**Theorem (Tofigh–Hallett–Lagergren, 2011).** Under the hypotheses above, a DTL scenario minimizing $\delta\cdot\#\mathrm{dup}+\tau\cdot\#\mathrm{transfer}$ over all scenarios can be computed in time polynomial in $\lvert G\rvert$ and $\lvert S\rvert$, while deciding whether an acyclic scenario of cost at most $k$ exists is NP-complete:

$$
\min_{\text{scenarios}}\big(\delta\,\#\mathrm{dup}+\tau\,\#\mathrm{transfer}\big)\ \text{is polynomial},\qquad \exists\ \text{acyclic scenario of cost}\le k\ \text{is NP-complete}.
$$

The polynomial algorithm is a dynamic program over pairs of gene-tree and species-tree vertices; the hardness comes from the global consistency of transfer directions with a timeline.

## Depends on

- [Optimality of the LCA reconciliation](../gene-tree-reconciliation-and-gene-duplication/lcareconciliation/lca-optimal.md)

## Proof depends on

- [Optimality of the LCA reconciliation](../gene-tree-reconciliation-and-gene-duplication/lcareconciliation/lca-optimal.md)
- [Auxiliary-graph criterion for time-consistent reconciliation](../time-consistent-reconciliation-maps/auxiliary-graph-criterion-for-time-consistent-reconciliation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. DTL scenarios, event costs and time-consistency (acyclicity) constraints.
2. Dynamic programming over gene and species tree vertices for the unconstrained problem.
3. Reduction proving NP-hardness of the acyclic version.

## Sources

- [A. Tofigh, M. Hallett and J. Lagergren, *Simultaneous Identification of Duplications and Lateral Gene Transfers*, IEEE/ACM Transactions on Computational Biology and Bioinformatics (2011)](https://doi.org/10.1109/tcbb.2010.14)
