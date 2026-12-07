# TOPOLOGICAL BANDWIDTH is NP-complete

The decision problem TOPOLOGICAL BANDWIDTH belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOPOLOGICAL BANDWIDTH belongs to NP](topological-bandwidth-mem-np.md), and [SAT reduces to TOPOLOGICAL BANDWIDTH](sat-dec-poly-many-one-red-topological-ba.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TOPOLOGICAL BANDWIDTH as a decision problem](topological-bandwidth-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TOPOLOGICAL BANDWIDTH belongs to NP](topological-bandwidth-mem-np.md)
- [SAT reduces to TOPOLOGICAL BANDWIDTH](sat-dec-poly-many-one-red-topological-ba.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- F. S. Makedon, C. H. Papadimitriou and I. H. Sudborough, "Topological bandwidth", SIAM Journal on Algebraic and Discrete Methods 6 (1985), 418-444, doi:10.1137/0606044 (conference version: CAAP '83, Lecture Notes in Computer Science (1983), 317-331, doi:10.1007/3-540-12727-5_19).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the underlying measure).
