# PERIODIC EVENT SCHEDULING is NP-complete

The decision problem PERIODIC EVENT SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PERIODIC EVENT SCHEDULING belongs to NP](periodic-event-scheduling-mem-np.md), and [SAT reduces to PERIODIC EVENT SCHEDULING](sat-dec-poly-many-one-red-periodic-event.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PERIODIC EVENT SCHEDULING as a decision problem](periodic-event-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PERIODIC EVENT SCHEDULING belongs to NP](periodic-event-scheduling-mem-np.md)
- [SAT reduces to PERIODIC EVENT SCHEDULING](sat-dec-poly-many-one-red-periodic-event.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Serafini and W. Ukovich, "A mathematical model for periodic scheduling problems", SIAM Journal on Discrete Mathematics 2 (1989), 550-581, doi:10.1137/0402049.
