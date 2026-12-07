# CAPACITY REPRESENTATIVES is NP-complete

The CAPACITY REPRESENTATIVES decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CAPACITY REPRESENTATIVES belongs to NP](capacity-representatives-mem-np.md), and [SAT reduces to CAPACITY REPRESENTATIVES](sat-dec-poly-many-one-red-capacity-repre.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CAPACITY REPRESENTATIVES as a decision problem](capacity-representatives-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CAPACITY REPRESENTATIVES belongs to NP](capacity-representatives-mem-np.md)
- [SAT reduces to CAPACITY REPRESENTATIVES](sat-dec-poly-many-one-red-capacity-repre.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, MAXIMUM CAPACITY REPRESENTATIVES.
- M. Bellare, "Interactive proofs and approximation: reductions from two provers in one round", Proceedings of the 2nd Israel Symposium on Theory and Computing Systems (ISTCS 1993), 266-274, doi:10.1109/ISTCS.1993.253462.
