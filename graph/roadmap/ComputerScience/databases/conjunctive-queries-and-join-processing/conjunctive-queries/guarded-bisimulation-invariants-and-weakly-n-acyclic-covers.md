# Guarded bisimilar covers and weakly N-acyclic covers

Fix a finite relational signature $\tau$ (without individual constants).

A *guarded bisimilar cover* $\pi : \mathfrak B \xrightarrow{\sim} \mathfrak A$ of $\tau$-structures is a surjective homomorphism $\pi : \mathfrak B \to \mathfrak A$ such that $\{(\bar b, \pi(\bar b)) : \bar b \text{ maximal guarded in } \mathfrak B\}$ induces a guarded bisimulation between $\mathfrak B$ and $\mathfrak A$. For $N \ge 1$, a cover $\pi : \mathfrak B \xrightarrow{\sim} \mathfrak A$ is *weakly $N$-acyclic* if for every homomorphism $h : Q \to \mathfrak B$ from a finite $\tau$-structure $Q$ of domain size $|Q| \le N$, the composite $\pi \circ h : Q \to \mathfrak A$ is guarded tree decomposable. Hypergraph covers are defined analogously with the additional requirement that the projection be injective on every hyperedge.

## Depends on

- [Guarded fragment of first-order logic](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)
- [Guarded sets and the hypergraph of a structure](guarded-sets-and-the-hypergraph-of-a-structure.md)
- [Guarded bisimulation and the guarded bisimulation invariant](guarded-bisimulation-and-the-guarded-bisimulation-invariant.md)
- [N-conformal, chordal and guarded tree decomposable hypergraphs](n-conformal-chordal-and-guarded-tree-decomposable-hypergraphs.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014, arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>, Section 2.2 (Definition 2.3 of weakly $N$-acyclic covers, pp. 10–11).
