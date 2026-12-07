# ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS is NP-complete

The decision problem [ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS](envy-free-allocation-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS belongs to NP](envy-free-allocation-mem-np.md), and [SAT reduces to ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS](sat-dec-poly-many-one-red-envy-free-allo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Envy Free Allocation Dec](envy-free-allocation-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS belongs to NP](envy-free-allocation-mem-np.md)
- [SAT reduces to ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS](sat-dec-poly-many-one-red-envy-free-allo.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. J. Lipton, E. Markakis, E. Mossel, and A. Saberi, "On approximately fair allocations of indivisible goods", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 125-131, doi:10.1145/988772.988792, Section 3.1.1.
