# DIRECTED BANDWIDTH is NP-complete for rooted directed trees with maximum in-degree 1 and maximum out-degree at most 2

The DIRECTED BANDWIDTH for rooted directed trees with out-degree at most 2 decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED BANDWIDTH belongs to NP for rooted directed trees with maximum in-degree 1 and maximum out-degree at most 2](directed-bandwidth-rooted-trees-mem-np.md), and [SAT reduces to DIRECTED BANDWIDTH for rooted directed trees with maximum in-degree 1 and maximum out-degree at most 2](sat-dec-poly-many-one-red-directed-bandw.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED BANDWIDTH for rooted directed trees with out-degree at most 2 as a decision problem](directed-bandwidth-rooted-trees-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED BANDWIDTH belongs to NP for rooted directed trees with maximum in-degree 1 and maximum out-degree at most 2](directed-bandwidth-rooted-trees-mem-np.md)
- [SAT reduces to DIRECTED BANDWIDTH for rooted directed trees with maximum in-degree 1 and maximum out-degree at most 2](sat-dec-poly-many-one-red-directed-bandw.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT41] DIRECTED BANDWIDTH, p. 200 (comment: "Remains NP-complete for rooted directed trees with maximum in-degree 1 and maximum out-degree at most 2.").
- M. R. Garey, R. L. Graham, D. S. Johnson, and D. E. Knuth, "Complexity results for bandwidth minimization", SIAM Journal on Applied Mathematics 34 (1978), 477-495, doi:10.1137/0134037, Section 9.
