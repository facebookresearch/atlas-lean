# STATIC PUZZNIC SOLVABILITY (CUBIC) is NP-complete

The decision problem [STATIC PUZZNIC SOLVABILITY (CUBIC)](static-puzznic-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STATIC PUZZNIC SOLVABILITY (CUBIC) belongs to NP](static-puzznic-mem-np.md), and [SAT reduces to STATIC PUZZNIC SOLVABILITY (CUBIC)](sat-dec-poly-many-one-red-static-puzznic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Static Puzznic Dec](static-puzznic-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STATIC PUZZNIC SOLVABILITY (CUBIC) belongs to NP](static-puzznic-mem-np.md)
- [SAT reduces to STATIC PUZZNIC SOLVABILITY (CUBIC)](sat-dec-poly-many-one-red-static-puzznic.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Anderson, Hvattum and Salamon (2026), Theorem 1; Espasa et al. (2024); Friedman (2001).
