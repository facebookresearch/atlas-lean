# TEMPORAL CONSTRAINT SATISFACTION is NP-complete

The decision problem [TEMPORAL CONSTRAINT SATISFACTION](temporal-constraint-satisfaction-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TEMPORAL CONSTRAINT SATISFACTION belongs to NP](temporal-constraint-satisfaction-mem-np.md), and [SAT reduces to TEMPORAL CONSTRAINT SATISFACTION](sat-dec-poly-many-one-red-temporal-const.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Temporal Constraint Satisfaction Dec](temporal-constraint-satisfaction-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TEMPORAL CONSTRAINT SATISFACTION belongs to NP](temporal-constraint-satisfaction-mem-np.md)
- [SAT reduces to TEMPORAL CONSTRAINT SATISFACTION](sat-dec-poly-many-one-red-temporal-const.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Dechter, Meiri, and Pearl (1991), Theorem 4.1.
