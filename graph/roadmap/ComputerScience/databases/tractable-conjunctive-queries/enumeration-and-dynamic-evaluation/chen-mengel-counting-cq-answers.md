# Chen-Mengel: trichotomy for counting answers to conjunctive queries

For classes of bounded-arity conjunctive queries, counting answers is tractable when the free-variable-fixing cores and their contracts have bounded treewidth, equivalent to parameterized clique when only the contracts do, and at least as hard as counting cliques otherwise.

**Theorem (Chen and Mengel, 2015).** A conjunctive query is a pair $(\mathfrak{A}, S)$ of a finite structure $\mathfrak A$ over a vocabulary of bounded arity (its body) and a set $S$ of free variables (elements of $\mathfrak A$); its answers on a structure $\mathfrak{B}$ are the distinct restrictions to $S$ of the homomorphisms $\mathfrak{A} \to \mathfrak{B}$, and $\#\mathrm{CQ}$ asks for their number $\lvert \mathrm{hom}(\mathfrak A, \mathfrak B, S) \rvert$ (not the number of homomorphisms). The *core* of $(\mathfrak A, S)$ is the core of the augmented structure in which each $a \in S$ receives its own unary predicate $\{a\}$, so free variables are fixed. For a hypergraph $H$ with vertex set $V$ and $S \subseteq V$, let $C$ be the vertex set of a connected component of $H[V \setminus S]$, $E_C$ the hyperedges meeting $C$ and $V_C = \bigcup E_C$; then $H[V_C]$ is an *$S$-component*. Following Definition 21, $\mathrm{contract}(H, S)$ is obtained from $H$ by adding an edge $\{u, v\}$ for every pair of vertices $u, v$ lying in a common $S$-component and then deleting the vertices of $V \setminus S$, where deleting a vertex removes it from every hyperedge and keeps the remaining (nonempty) hyperedges; in particular all hyperedges of $H$ among free variables are kept. For a query, $\mathrm{contract}$ is applied to the hypergraph of its core. For a class $\mathcal{C}$ of conjunctive queries (Theorem 22):

1. if the cores of the queries in $\mathcal{C}$ and their contracts have bounded treewidth, then counting answers, as the promise problem restricted to $\mathcal C$, is solvable in polynomial time, and fixed-parameter tractable when parameterized by the query;
2. if the cores have unbounded treewidth but the contracts have bounded treewidth, the problem is equivalent to the parameterized clique problem under counting slice reductions;
3. if the contracts have unbounded treewidth, there is a counting slice reduction from parameterized counting of cliques to the problem.

For recursively enumerable classes (Theorem 23) this gives: in case 1 the class is tractable; in case 2 it is not tractable unless the parameterized clique problem is fixed-parameter tractable; in case 3 it is not tractable unless counting cliques is fixed-parameter tractable.

## Expansion

Using the free-variable-fixing core is essential, because it preserves the number of answers while removing redundant quantified parts. The tractable case counts the answers by dynamic programming over a tree decomposition of the contract, which describes how the free variables interact through the quantified parts, combined with decision procedures over tree decompositions of the core for the $S$-components; counting distinct projected assignments is not the same as counting homomorphisms, which is why the contract rather than the plain query hypergraph controls the count. In case 2 deciding existence is as hard as clique by Grohe's theorem, and counting reduces to decision because the bounded-treewidth contract allows counting the free parts given a decision oracle. In case 3, large grid minors in the contracts are used to encode counting cliques. The framework of counting slice reductions makes these statements uniform across the class.

Key unstated prerequisites needed before this node is ready for formalization:

- Cores of conjunctive queries, their hypergraphs and $S$-components.
- The contract construction and the classifications of Grohe and of Durand and Mengel.
- Counting slice reductions, parameterized clique and parameterized counting of cliques.

## Depends on

- [Treewidth of a conjunctive query](../treewidth-of-a-conjunctive-query.md)
- [Minimizations and cores of conjunctive queries](../../conjunctive-queries/cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

- [Grohe's characterization of tractable classes of conjunctive queries](../grohe-characterization-of-tractable-cq-classes.md)
- [Treewidth of a conjunctive query](../treewidth-of-a-conjunctive-query.md)
- [Minimizations and cores of conjunctive queries](../../conjunctive-queries/cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)
- [Parameterized complexity: FPT and W[1]-completeness of Clique](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/parameterized-clique-w1-complete.md)

## Sources

- H. Chen and S. Mengel, "A trichotomy in the complexity of counting answers to conjunctive queries", Proceedings of the 18th International Conference on Database Theory (ICDT 2015), LIPIcs 31, Schloss Dagstuhl, pp. 110–126, [doi:10.4230/LIPIcs.ICDT.2015.110](https://doi.org/10.4230/LIPIcs.ICDT.2015.110) (Definition 21 (contract), Theorem 22 and Theorem 23).
