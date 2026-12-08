# METRIC TRAVELING K-SALESPERSON is NP-complete

The decision problem [METRIC TRAVELING K-SALESPERSON](metric-traveling-ksalesperson-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC TRAVELING K-SALESPERSON belongs to NP](metric-traveling-ksalesperson-mem-np.md), and [SAT reduces to METRIC TRAVELING K-SALESPERSON](sat-dec-poly-many-one-red-metric-traveli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Metric Traveling KSalesperson Dec](metric-traveling-ksalesperson-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC TRAVELING K-SALESPERSON belongs to NP](metric-traveling-ksalesperson-mem-np.md)
- [SAT reduces to METRIC TRAVELING K-SALESPERSON](sat-dec-poly-many-one-red-metric-traveli.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), MINIMUM METRIC TRAVELING K-SALESPERSON PROBLEM (decision version).
- G. N. Frederickson, M. S. Hecht, and C. E. Kim, "Approximation algorithms for some routing problems", SIAM Journal on Computing 7 (1978), 178-193, doi:10.1137/0207017 (the k-person min-max tour problem).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND22] TRAVELING SALESMAN (NP-complete with distances in `{1, 2}`, which satisfy the triangle inequality).
