# COVERING BY CLIQUES is NP-complete

The COVERING BY CLIQUES decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

INTERSECTION GRAPH BASIS ([GT59]) is equivalent to COVERING BY CLIQUES (Erdős, Goodman and Pósa 1966, §3 and Theorem 3; not proved here), so this also establishes its NP-completeness.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COVERING BY CLIQUES belongs to NP](covering-by-cliques-mem-np.md), and [SAT reduces to COVERING BY CLIQUES](sat-dec-poly-many-one-red-covering-by-cl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COVERING BY CLIQUES as a decision problem](covering-by-cliques-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COVERING BY CLIQUES belongs to NP](covering-by-cliques-mem-np.md)
- [SAT reduces to COVERING BY CLIQUES](sat-dec-poly-many-one-red-covering-by-cl.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT17] COVERING BY CLIQUES and problem [GT59] INTERSECTION GRAPH BASIS.
- L. T. Kou, L. J. Stockmeyer, and C. K. Wong, "Covering edges by cliques with regard to keyword conflicts and intersection graphs", Communications of the ACM 21 (1978), 135-139, doi:10.1145/359340.359346.
- J. Orlin, "Contentment in graph theory: covering graphs with cliques", Indagationes Mathematicae (Proceedings) 80 (1977), 406-424, doi:10.1016/1385-7258(77)90055-5.
- P. Erdős, A. W. Goodman and L. Pósa, "The representation of a graph by set intersections", Canadian Journal of Mathematics 18 (1966), 106-112, doi:10.4153/CJM-1966-014-3, §3, p. 108: a cover of a graph by $N$ complete subgraphs gives a representation by subsets of an $N$-element set, and conversely (Theorem 3).
