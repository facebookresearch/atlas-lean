# ENVY-FREE PRICING for unit-demand consumers with unlimited supply is NP-complete

The decision problem ENVY-FREE PRICING for unit-demand consumers with unlimited supply belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ENVY-FREE PRICING for unit-demand consumers with unlimited supply belongs to NP](envy-free-pricing-mem-np.md), and [SAT reduces to ENVY-FREE PRICING for unit-demand consumers with unlimited supply](sat-dec-poly-many-one-red-envy-free-pric.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ENVY-FREE PRICING for unit-demand consumers with unlimited supply as a decision problem](envy-free-pricing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ENVY-FREE PRICING for unit-demand consumers with unlimited supply belongs to NP](envy-free-pricing-mem-np.md)
- [SAT reduces to ENVY-FREE PRICING for unit-demand consumers with unlimited supply](sat-dec-poly-many-one-red-envy-free-pric.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. Guruswami, J. D. Hartline, A. R. Karlin, D. Kempe, C. Kenyon and F. McSherry, "On profit-maximizing envy-free pricing", Proceedings of the Sixteenth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2005), 1164-1173, doi:10.5555/1070432.1070598 (Section 2, Definitions 2.1 and 2.2; Section 1: the problems are "not only NP-complete, but APX-hard"; Theorem 3.1: the unit-demand problem is APX-hard even with unlimited supply, by a reduction from VERTEX COVER).
