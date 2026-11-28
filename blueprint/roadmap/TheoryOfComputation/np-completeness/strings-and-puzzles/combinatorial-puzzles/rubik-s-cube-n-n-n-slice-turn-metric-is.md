# RUBIK'S CUBE (n × n × n, Slice Turn Metric) is NP-complete

The decision problem [RUBIK'S CUBE (n × n × n, Slice Turn Metric)](rubiks-cube-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP](rubiks-cube-mem-np.md), and [SAT reduces to RUBIK'S CUBE (n × n × n, Slice Turn Metric)](sat-dec-poly-many-one-red-rubiks-cube.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Rubiks Cube Dec](rubiks-cube-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP](rubiks-cube-mem-np.md)
- [SAT reduces to RUBIK'S CUBE (n × n × n, Slice Turn Metric)](sat-dec-poly-many-one-red-rubiks-cube.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Demaine, Eisenstat and Rudoy (2018), Problem 2.
