# SIMULTANEOUS INCONGRUENCES is NP-complete

The decision problem [SIMULTANEOUS INCONGRUENCES](simultaneous-incongruences-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMULTANEOUS INCONGRUENCES belongs to NP](simultaneous-incongruences-mem-np.md), and [SAT reduces to SIMULTANEOUS INCONGRUENCES](sat-dec-poly-many-one-red-simultaneous-i.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Simultaneous Incongruences Dec](simultaneous-incongruences-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMULTANEOUS INCONGRUENCES belongs to NP](simultaneous-incongruences-mem-np.md)
- [SAT reduces to SIMULTANEOUS INCONGRUENCES](sat-dec-poly-many-one-red-simultaneous-i.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN2]; Stockmeyer and Meyer (1973).
