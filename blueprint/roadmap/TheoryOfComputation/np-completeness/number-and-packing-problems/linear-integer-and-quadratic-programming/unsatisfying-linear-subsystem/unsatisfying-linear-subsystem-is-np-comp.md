# UNSATISFYING LINEAR SUBSYSTEM is NP-complete

The decision problem [UNSATISFYING LINEAR SUBSYSTEM](unsatisfying-linear-subsystem-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNSATISFYING LINEAR SUBSYSTEM belongs to NP](unsatisfying-linear-subsystem-mem-np.md), and [SAT reduces to UNSATISFYING LINEAR SUBSYSTEM](sat-dec-poly-many-one-red-unsatisfying-l.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unsatisfying Linear Subsystem Dec](unsatisfying-linear-subsystem-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNSATISFYING LINEAR SUBSYSTEM belongs to NP](unsatisfying-linear-subsystem-mem-np.md)
- [SAT reduces to UNSATISFYING LINEAR SUBSYSTEM](sat-dec-poly-many-one-red-unsatisfying-l.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MINIMUM UNSATISFYING LINEAR SUBSYSTEM; Amaldi and Kann (1995).
