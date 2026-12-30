# N-conformal, chordal and guarded tree decomposable hypergraphs

Fix a finite relational signature $\tau$ (without individual constants).

For $N \ge 1$, a hypergraph $H$ (or a $\tau$-structure $\mathfrak A$ via $H[\mathfrak A]$) is *$N$-conformal* (respectively *conformal*) if every clique of size at most $N$ (respectively every finite clique) in its Gaifman graph is contained in a hyperedge, and *$N$-chordal* (respectively *chordal*) if every cycle of length greater than $3$ and at most $N$ (respectively every cycle of length greater than $3$) in its Gaifman graph has a chord. A hypergraph is *acyclic* if it is both conformal and chordal. A $\tau$-structure $\mathfrak A$ is *guarded tree decomposable* if it admits a tree decomposition whose bags are guarded sets in $\mathfrak A$. A homomorphism $h : Q \to \mathfrak A$ between $\tau$-structures is *guarded tree decomposable* if there exist a guarded tree-decomposable $\tau$-structure $T$ and homomorphisms $f : Q \to T$ and $g : T \to \mathfrak A$ such that $h = g \circ f$.

## Remarks

The linked page on tree decompositions uses a finite tree. This page does not settle whether a guarded tree decomposition of a structure may use an infinite tree.

## Depends on

- [Guarded sets and the hypergraph of a structure](guarded-sets-and-the-hypergraph-of-a-structure.md)
- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md), for a graph

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014, arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>, Section 2.2 (conformality, chordality, acyclicity and guarded tree decompositions, pp. 10–11).
