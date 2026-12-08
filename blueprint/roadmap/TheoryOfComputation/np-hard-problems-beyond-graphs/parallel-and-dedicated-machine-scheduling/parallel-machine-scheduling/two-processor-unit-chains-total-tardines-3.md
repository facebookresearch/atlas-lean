# TWO-PROCESSOR UNIT TASKS WITH CHAIN PRECEDENCE, TOTAL TARDINESS is NP-complete

The decision problem TWO-PROCESSOR UNIT TASKS WITH CHAIN PRECEDENCE, TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS `P2|chains;p_i=1|ΣT_i` belongs to NP](two-processor-unit-chains-total-tardines-3-2.md), and [SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS `P2|chains;p_i=1|ΣT_i`](sat-dec-poly-many-one-red-two-processor-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT TASKS WITH CHAIN PRECEDENCE, TOTAL TARDINESS as a decision problem](two-processor-unit-chains-total-tardines-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS `P2|chains;p_i=1|ΣT_i` belongs to NP](two-processor-unit-chains-total-tardines-3-2.md)
- [SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS `P2|chains;p_i=1|ΣT_i`](sat-dec-poly-many-one-red-two-processor-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `pqr_nop` (parallel machine problems without preemption), entry `P2|chains;p_i=1|ΣU_i, ΣT_i` (minimal NP-hard in the strong sense, justified by the single-machine problem).
- J. Y.-T. Leung and G. H. Young, "Minimizing total tardiness on a single machine with precedence constraints", ORSA Journal on Computing 2 (1990), 346-352, doi:10.1287/ijoc.2.4.346 (`1|chains, p_j = 1|ΣT_j` is NP-hard in the strong sense).
