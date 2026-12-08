# H-MATCHING is NP-complete

Let $H$ be a pattern graph on $\{0, \dots, m-1\}$ with a simple edge list (no duplicate edges in
either orientation, no loops, endpoints less than $m$) that has a connected component with at
least $3$ vertices. Then the decision problem [H-MATCHING](h-matching-dec.md) for $H$ belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [H-MATCHING belongs to NP for every fixed `H` with a connected component of at least 3 vertices](h-matching-mem-np.md), and [SAT reduces to H-MATCHING for every fixed `H` with a connected component of at least 3 vertices](sat-dec-poly-many-one-red-h-matching.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [H-MATCHING as a decision problem](h-matching-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [H-MATCHING belongs to NP for every fixed `H` with a connected component of at least 3 vertices](h-matching-mem-np.md)
- [SAT reduces to H-MATCHING for every fixed `H` with a connected component of at least 3 vertices](sat-dec-poly-many-one-red-h-matching.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MAXIMUM H-MATCHING (the decision version of the optimization problem stated here).
- D. G. Kirkpatrick and P. Hell, "On the completeness of a generalized matching problem", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (1978), 240-245, doi:10.1145/800133.804353.
- D. G. Kirkpatrick and P. Hell, "On the complexity of general graph factor problems", SIAM Journal on Computing 12(3) (1983), 601-609, doi:10.1137/0212040.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), comment to problem [GT12] PARTITION INTO ISOMORPHIC SUBGRAPHS.
