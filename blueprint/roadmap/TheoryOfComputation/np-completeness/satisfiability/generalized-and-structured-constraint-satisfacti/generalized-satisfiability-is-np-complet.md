# GENERALIZED SATISFIABILITY is NP-complete

The decision problem [GENERALIZED SATISFIABILITY](generalized-satisfiability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED SATISFIABILITY belongs to NP](generalized-satisfiability-mem-np.md), and [SAT reduces to GENERALIZED SATISFIABILITY](sat-dec-poly-many-one-red-generalized-sa-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Generalized Satisfiability Dec](generalized-satisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GENERALIZED SATISFIABILITY belongs to NP](generalized-satisfiability-mem-np.md)
- [SAT reduces to GENERALIZED SATISFIABILITY](sat-dec-poly-many-one-red-generalized-sa-3.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO6]; Schaefer (1978).
