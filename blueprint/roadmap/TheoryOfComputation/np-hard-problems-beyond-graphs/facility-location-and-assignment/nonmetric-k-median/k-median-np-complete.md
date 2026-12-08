# k-MEDIAN (GENERALIZED, NONMETRIC) is NP-complete

The k-MEDIAN decision problem is in NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [k-MEDIAN (GENERALIZED, NONMETRIC) belongs to NP](k-median-mem-np.md), and [SAT reduces to k-MEDIAN (GENERALIZED, NONMETRIC)](sat-dec-poly-many-one-red-k-median.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The k-MEDIAN decision problem](k-median-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [k-MEDIAN (GENERALIZED, NONMETRIC) belongs to NP](k-median-mem-np.md)
- [SAT reduces to k-MEDIAN (GENERALIZED, NONMETRIC)](sat-dec-poly-many-one-red-k-median.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Oded Kariv and S. Louis Hakimi, "An algorithmic approach to network location problems. II: The p-medians", SIAM Journal on Applied Mathematics 37 (1979), 539-560.
