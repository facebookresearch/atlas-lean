# MAXIMUM COVERAGE LOCATION ON A NETWORK is NP-complete

The decision problem MAXIMUM COVERAGE LOCATION ON A NETWORK belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM COVERAGE LOCATION ON A NETWORK belongs to NP](maximum-coverage-location-mem-np.md), and [SAT reduces to MAXIMUM COVERAGE LOCATION ON A NETWORK](sat-dec-poly-many-one-red-maximum-covera.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM COVERAGE LOCATION ON A NETWORK as a decision problem](maximum-coverage-location-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM COVERAGE LOCATION ON A NETWORK belongs to NP](maximum-coverage-location-mem-np.md)
- [SAT reduces to MAXIMUM COVERAGE LOCATION ON A NETWORK](sat-dec-poly-many-one-red-maximum-covera.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Megiddo, E. Zemel, and S. L. Hakimi, "The maximum coverage location problem", SIAM Journal on Algebraic and Discrete Methods 4 (1983), 253-261, doi:10.1137/0604028.
