# GRAND TOUR is NP-complete

The decision problem [GRAND TOUR](grand-tour-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAND TOUR belongs to NP](grand-tour-mem-np.md), and [SAT reduces to GRAND TOUR](sat-dec-poly-many-one-red-grand-tour.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Grand Tour Dec](grand-tour-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAND TOUR belongs to NP](grand-tour-mem-np.md)
- [SAT reduces to GRAND TOUR](sat-dec-poly-many-one-red-grand-tour.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kiatchaipipat and Ruangwises (2025), Section 2.1.
