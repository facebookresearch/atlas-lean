# SORTING BY TRANSPOSITIONS is NP-complete

The decision problem [SORTING BY TRANSPOSITIONS](sorting-by-transpositions-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SORTING BY TRANSPOSITIONS belongs to NP](sorting-by-transpositions-mem-np.md), and [SAT reduces to SORTING BY TRANSPOSITIONS](sat-dec-poly-many-one-red-sorting-by-tra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Sorting By Transpositions Dec](sorting-by-transpositions-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SORTING BY TRANSPOSITIONS belongs to NP](sorting-by-transpositions-mem-np.md)
- [SAT reduces to SORTING BY TRANSPOSITIONS](sat-dec-poly-many-one-red-sorting-by-tra.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Bulteau, Fertin and Rusu (2012).
