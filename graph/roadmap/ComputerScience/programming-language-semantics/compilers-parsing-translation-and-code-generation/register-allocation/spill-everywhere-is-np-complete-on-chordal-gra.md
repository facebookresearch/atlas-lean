# Spill everywhere is NP-complete on chordal graphs

The unit-weight decision version of [spill everywhere without holes](the-spill-everywhere-problem.md) on chordal graphs is NP-complete under polynomial-time many-one reductions. An input consists of an explicitly encoded finite simple undirected [chordal graph](perfect-elimination-orders-and-chordal-graphs.md) $G=(V,E)$ and nonnegative integers $r$ and $K$, both part of the input. Write $\omega(H)$ for the maximum size of a clique in a finite graph $H$, with $\omega(H)=0$ if $H$ has no vertices. The question is whether there is a set $S\subseteq V$ with $|S|\le K$ such that $\omega(G[V\setminus S])\le r$, where $G[V\setminus S]$ is the subgraph induced by the vertices not in $S$.

The problem remains NP-complete in the incremental case: $G$ is nonempty and the target is prescribed as $r=\Omega-1$, where $\Omega=\omega(G)$.

**Proof idea.** A certificate gives $S$ and a perfect elimination order of $G$. The order can be checked in polynomial time and restricts to a perfect elimination order of $G[V\setminus S]$. In either graph, a vertex and its later neighbors form a clique, and every nonempty clique is contained in the clique obtained from its first vertex. Thus both clique numbers can be computed in polynomial time from the order, including when deletion leaves the empty graph.

For hardness, reduce from EXACT COVER BY 3-SETS. For a ground set of size $3n>0$ and a nonempty collection of $m$ triples, use the padded-star construction below. Its subtree intersection graph is chordal and has clique number $m$. Set $K=n$ and $r=m-1$. The construction has at most $m+3nm$ subtrees, and testing pairs for intersection explicitly builds the graph in polynomial time. The padded-star lemma gives the required equivalence. A zero-size ground set is a yes-instance, and a nonempty ground set with no triples is a no-instance; map these to a one-vertex graph with $r=0$ and budgets $1$ and $0$, respectively. The same reduction proves hardness when $r$ is unrestricted.

## Depends on

- [The spill everywhere problem](the-spill-everywhere-problem.md)
- [Perfect elimination orders and chordal graphs](perfect-elimination-orders-and-chordal-graphs.md)

## Proof depends on

- [Perfect elimination orders and chordal graphs](perfect-elimination-orders-and-chordal-graphs.md)
- [EXACT COVER BY 3-SETS is NP-complete](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/covering-packing-and-exact-cover-of-set-systems/exact-cover-by-3-sets/exact-cover-by3-sets-np-complete.md)
- [Chordal graphs are subtree intersection graphs](chordal-graphs-are-subtree-intersection-graphs.md)
- [A padded star encodes exact cover by triples](a-padded-star-encodes-exact-cover-by-triples.md)

## Remarks

The [dominance elimination order](dominance-order-gives-a-perfect-elimination-order.md) makes interference graphs of strict SSA programs chordal. This reduction proves hardness on chordal graphs; that inclusion alone does not prove hardness on the subclass realized by strict SSA programs.

## Sources

- F. Bouchez, A. Darte, and F. Rastello, “On the Complexity of Spill Everywhere under SSA Form,” *Proceedings of LCTES 2007*, 2007, pp. 103–112; [open author version](https://arxiv.org/html/0710.3642v1), §3, the two decision-problem statements, Theorem 3.5 (Yannakakis), and Theorem 3.10 (From 3-exact cover) with Proof 3.11. The theorem and proof numbers are those in the linked HTML rendering.
- F. Gavril, *The intersection graphs of subtrees in trees are exactly the chordal graphs*, Journal of Combinatorial Theory, Series B 16(1):47–56, 1974 (used without proof in Bouchez, Darte and Rastello, 2007, arXiv:0710.3642v1, Section 1.1 and the proof of Theorem 6, citing M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, 1980, Theorem 4.8 and p. 92).
