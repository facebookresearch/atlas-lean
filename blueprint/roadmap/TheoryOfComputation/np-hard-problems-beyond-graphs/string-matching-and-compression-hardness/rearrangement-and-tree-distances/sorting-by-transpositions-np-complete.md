# SORTING BY TRANSPOSITIONS is NP-complete

The decision problem SORTING BY TRANSPOSITIONS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SORTING BY TRANSPOSITIONS belongs to NP](sorting-by-transpositions-mem-np.md), and [SAT reduces to SORTING BY TRANSPOSITIONS](sat-dec-poly-many-one-red-sorting-by-tra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Sorting By Transpositions Dec](sorting-by-transpositions-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SORTING BY TRANSPOSITIONS belongs to NP](sorting-by-transpositions-mem-np.md)
- [SAT reduces to SORTING BY TRANSPOSITIONS](sat-dec-poly-many-one-red-sorting-by-tra.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. Bulteau, G. Fertin and I. Rusu, "Sorting by transpositions is difficult", SIAM Journal on Discrete Mathematics 26 (2012), 1148-1180, doi:10.1137/110851390, arXiv:1011.1157.
