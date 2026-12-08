# EXPECTED RETRIEVAL COST is NP-complete

The decision problem [EXPECTED RETRIEVAL COST](expected-retrieval-cost-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXPECTED RETRIEVAL COST belongs to NP](expected-retrieval-cost-mem-np.md), and [SAT reduces to EXPECTED RETRIEVAL COST](sat-dec-poly-many-one-red-expected-retri-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Expected Retrieval Cost Dec](expected-retrieval-cost-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXPECTED RETRIEVAL COST belongs to NP](expected-retrieval-cost-mem-np.md)
- [SAT reduces to EXPECTED RETRIEVAL COST](sat-dec-poly-many-one-red-expected-retri-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR4] EXPECTED RETRIEVAL COST.
- R. A. Cody and E. G. Coffman, Jr., "Record allocation for minimizing expected retrieval costs on drum-like storage devices", Journal of the ACM 23 (1976), 103-115, doi:10.1145/321921.321933.
