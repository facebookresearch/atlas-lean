# DISJOINT CONNECTING PATHS is NP-complete

The decision problem DISJOINT CONNECTING PATHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DISJOINT CONNECTING PATHS belongs to NP](disjoint-connecting-paths-mem-np.md), and [SAT reduces to DISJOINT CONNECTING PATHS](sat-dec-poly-many-one-red-disjoint-conne.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DISJOINT CONNECTING PATHS as a decision problem](disjoint-connecting-paths-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DISJOINT CONNECTING PATHS belongs to NP](disjoint-connecting-paths-mem-np.md)
- [SAT reduces to DISJOINT CONNECTING PATHS](sat-dec-poly-many-one-red-disjoint-conne.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND40] DISJOINT CONNECTING PATHS.
- R. M. Karp, "On the computational complexity of combinatorial problems", Networks 5 (1975), 45-68, doi:10.1002/net.1975.5.1.45.
- J. F. Lynch, "The equivalence of theorem proving and the interconnection problem", ACM SIGDA Newsletter 5 (1975), 31-36, doi:10.1145/1061425.1061430.
