# RUBIK'S SQUARE is NP-complete

The decision problem [RUBIK'S SQUARE](rubiks-square-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RUBIK'S SQUARE belongs to NP](rubiks-square-mem-np.md), and [SAT reduces to RUBIK'S SQUARE](sat-dec-poly-many-one-red-rubiks-square.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Rubiks Square Dec](rubiks-square-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RUBIK'S SQUARE belongs to NP](rubiks-square-mem-np.md)
- [SAT reduces to RUBIK'S SQUARE](sat-dec-poly-many-one-red-rubiks-square.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Demaine, Eisenstat and Rudoy (2018), Problem 1.
