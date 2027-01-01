# Guarded sets and the hypergraph of a structure

Fix a finite relational signature $\tau$ (without individual constants) and let $w = \mathrm{width}(\tau)$ be the maximum arity of a relation symbol in $\tau$, with $w=0$ if $\tau$ has no relation symbols.

Guarded sets and guarded tuples of a $\tau$-structure $\mathfrak A$ are those of [guarded bisimulation](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-bisimulation.md), with one difference: here a guarded set is always nonempty, that is, it is a singleton or a nonempty subset of the set of components of a fact $R^{\mathfrak A}(\bar a)$. A guarded set is *maximal guarded* if no guarded subset properly contains it.

A *hypergraph* is a pair $H = (V, S)$ with $S \subseteq \mathcal P(V)$; its *width* is the supremum of the sizes $|s|$ of its hyperedges $s \in S$, with width $0$ if $S$ is empty and width $\infty$ if the sizes are unbounded or a hyperedge is infinite. Its *Gaifman graph* $\Gamma(H)$ is the undirected graph on $V$ whose edges are the distinct pairs $\{u, v\}$ contained in some hyperedge $s \in S$. The hypergraph $H[\mathfrak A]$ associated with $\mathfrak A$ has the domain of $\mathfrak A$ as vertex set and **only the maximal guarded subsets** of $\mathfrak A$ as hyperedges, unlike the hypergraph of all guarded sets on the page on guarded bisimulation; the *Gaifman graph* of $\mathfrak A$ is $\Gamma[\mathfrak A] = \Gamma(H[\mathfrak A])$.

## Depends on

- [Guarded bisimulation](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-bisimulation.md), for guarded sets and tuples

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014, arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>, Section 2.1 (guarded sets, pp. 8–9) and Section 2.2 (hypergraphs, pp. 10–11).
