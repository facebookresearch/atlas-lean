# SORTING BY REVERSALS is NP-complete

The decision problem [SORTING BY REVERSALS](sorting-by-reversals-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SORTING BY REVERSALS belongs to NP](sorting-by-reversals-mem-np.md), and [SAT reduces to SORTING BY REVERSALS](sat-dec-poly-many-one-red-sorting-by-rev.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Sorting by reversals as a decision problem](sorting-by-reversals-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SORTING BY REVERSALS belongs to NP](sorting-by-reversals-mem-np.md)
- [SAT reduces to SORTING BY REVERSALS](sat-dec-poly-many-one-red-sorting-by-rev.md)
- [Cook–Levin theorem](../../../../np-completeness/cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Caprara (1999); Crescenzi and Kann, MINIMUM SORTING BY REVERSALS.
