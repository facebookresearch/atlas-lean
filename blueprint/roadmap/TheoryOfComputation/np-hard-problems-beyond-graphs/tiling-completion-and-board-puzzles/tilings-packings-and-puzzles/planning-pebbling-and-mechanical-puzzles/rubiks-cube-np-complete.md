# RUBIK'S CUBE (n × n × n, SLICE TURN METRIC) is NP-complete

The decision problem RUBIK'S CUBE (n × n × n, SLICE TURN METRIC) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP](rubiks-cube-mem-np.md), and [SAT reduces to RUBIK'S CUBE (n × n × n, Slice Turn Metric)](sat-dec-poly-many-one-red-rubiks-cube.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Rubiks Cube Dec](rubiks-cube-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP](rubiks-cube-mem-np.md)
- [SAT reduces to RUBIK'S CUBE (n × n × n, Slice Turn Metric)](sat-dec-poly-many-one-red-rubiks-cube.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. D. Demaine, S. Eisenstat and M. Rudoy, "Solving the Rubik's Cube Optimally is NP-complete", 35th Symposium on Theoretical Aspects of Computer Science (STACS 2018), LIPIcs 96 (2018), 24:1-24:13, doi:10.4230/LIPIcs.STACS.2018.24, Problem 2 (the STM Rubik's Cube problem).
