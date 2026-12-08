# PERFECT H-PACKING is NP-complete

For every valid pattern $H = (m, hs)$, the decision problem PERFECT H-PACKING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PERFECT H-PACKING belongs to NP for every fixed `H` with a connected component of at least 3 vertices](perfect-hpacking-mem-np.md), and [SAT reduces to PERFECT H-PACKING for every fixed `H` with a connected component of at least 3 vertices](sat-dec-poly-many-one-red-perfect-hpacki.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Perfect HPacking Dec](perfect-hpacking-dec.md)
- [Valid packing patterns](valid-pattern.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PERFECT H-PACKING belongs to NP for every fixed `H` with a connected component of at least 3 vertices](perfect-hpacking-mem-np.md)
- [SAT reduces to PERFECT H-PACKING for every fixed `H` with a connected component of at least 3 vertices](sat-dec-poly-many-one-red-perfect-hpacki.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. G. Kirkpatrick and P. Hell, "On the completeness of a generalized matching problem", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (1978), 240-245, doi:10.1145/800133.804353.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), comment to problem [GT12] PARTITION INTO ISOMORPHIC SUBGRAPHS.
