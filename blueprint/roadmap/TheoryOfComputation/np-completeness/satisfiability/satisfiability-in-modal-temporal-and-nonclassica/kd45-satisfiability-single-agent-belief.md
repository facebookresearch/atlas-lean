# KD45 SATISFIABILITY (single-agent belief) is NP-complete

The decision problem [KD45 SATISFIABILITY (single-agent belief)](kd45-satisfiability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KD45 SATISFIABILITY (single-agent belief) belongs to NP](kd45-satisfiability-mem-np.md), and [SAT reduces to KD45 SATISFIABILITY (single-agent belief)](sat-dec-poly-many-one-red-kd45-satisfiab.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Kd45 Satisfiability Dec](kd45-satisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KD45 SATISFIABILITY (single-agent belief) belongs to NP](kd45-satisfiability-mem-np.md)
- [SAT reduces to KD45 SATISFIABILITY (single-agent belief)](sat-dec-poly-many-one-red-kd45-satisfiab.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Halpern and Moses (1992); Halpern and Rêgo (2007).
