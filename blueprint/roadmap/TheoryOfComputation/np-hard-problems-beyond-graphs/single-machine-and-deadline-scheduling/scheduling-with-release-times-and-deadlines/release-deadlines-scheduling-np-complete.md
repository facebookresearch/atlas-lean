# SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES is NP-complete

The
decision problem SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES belongs to NP](release-deadlines-scheduling-mem-np.md), and [SAT reduces to SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES](sat-dec-poly-many-one-red-release-deadli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Single-machine scheduling with release times and deadlines as a decision problem](release-deadlines-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES belongs to NP](release-deadlines-scheduling-mem-np.md)
- [SAT reduces to SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES](sat-dec-poly-many-one-red-release-deadli.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Jan Karel Lenstra, Alexander H. G. Rinnooy Kan, and Peter Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362 (strong NP-hardness of nonpreemptive 1|r_j|L_max; feasibility is L_max <= 0).
