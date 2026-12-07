# MIN-SUM MULTICENTER is NP-complete

The decision problem [MIN-SUM MULTICENTER](min-sum-multicenter-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MIN-SUM MULTICENTER belongs to NP](min-sum-multicenter-mem-np.md), and [SAT reduces to MIN-SUM MULTICENTER](sat-dec-poly-many-one-red-min-sum-multic-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Min Sum Multicenter Dec](min-sum-multicenter-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MIN-SUM MULTICENTER belongs to NP](min-sum-multicenter-mem-np.md)
- [SAT reduces to MIN-SUM MULTICENTER](sat-dec-poly-many-one-red-min-sum-multic-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND51] MIN-SUM MULTICENTER.
- O. Kariv and S. L. Hakimi, "An algorithmic approach to network location problems. II: The p-medians", SIAM Journal on Applied Mathematics 37 (1979), 539-560, doi:10.1137/0137041.
