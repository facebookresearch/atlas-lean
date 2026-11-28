# MINIMUM DISJUNCTIVE NORMAL FORM is NP-complete

The decision problem [MINIMUM DISJUNCTIVE NORMAL FORM](minimum-disjunctive-normal-form-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP](minimum-disjunctive-normal-form-mem-np.md), and [SAT reduces to MINIMUM DISJUNCTIVE NORMAL FORM](sat-dec-poly-many-one-red-minimum-disjun.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Disjunctive Normal Form Dec](minimum-disjunctive-normal-form-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP](minimum-disjunctive-normal-form-mem-np.md)
- [SAT reduces to MINIMUM DISJUNCTIVE NORMAL FORM](sat-dec-poly-many-one-red-minimum-disjun.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO9]; Gimpel (1965); Allender, Hellerstein, McCabe, Pitassi, and Saks (2008).
