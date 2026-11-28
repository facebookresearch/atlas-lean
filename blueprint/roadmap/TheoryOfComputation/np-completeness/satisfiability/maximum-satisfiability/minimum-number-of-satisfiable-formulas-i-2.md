# MINIMUM NUMBER OF SATISFIABLE FORMULAS is NP-complete

The decision problem [MINIMUM NUMBER OF SATISFIABLE FORMULAS](minimum-number-of-satisfiable-formulas-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM NUMBER OF SATISFIABLE FORMULAS belongs to NP](minimum-number-of-satisfiable-formulas-m.md), and [SAT reduces to MINIMUM NUMBER OF SATISFIABLE FORMULAS](sat-dec-poly-many-one-red-minimum-number.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Number Of Satisfiable Formulas Dec](minimum-number-of-satisfiable-formulas-d.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM NUMBER OF SATISFIABLE FORMULAS belongs to NP](minimum-number-of-satisfiable-formulas-m.md)
- [SAT reduces to MINIMUM NUMBER OF SATISFIABLE FORMULAS](sat-dec-poly-many-one-red-minimum-number.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MINIMUM NUMBER OF SATISFIABLE FORMULAS; Kann (1993); Kohli, Krishnamurti, and Mirchandani (1994).
