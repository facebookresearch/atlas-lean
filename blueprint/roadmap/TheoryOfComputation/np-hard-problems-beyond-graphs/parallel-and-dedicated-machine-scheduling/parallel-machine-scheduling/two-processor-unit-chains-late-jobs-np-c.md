# TWO-PROCESSOR UNIT TASKS WITH CHAINS, LATE JOBS is NP-complete

The decision problem TWO-PROCESSOR UNIT TASKS WITH CHAINS, LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS `P2|chains;p_i=1|ΣU_i` belongs to NP](part-02/two-processor-unit-chains-late-jobs-mem.md), and [SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS `P2|chains;p_i=1|ΣU_i`](part-02/sat-dec-poly-many-one-red-two-processor-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT TASKS WITH CHAINS, LATE JOBS as a decision problem](two-processor-unit-chains-late-jobs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS `P2|chains;p_i=1|ΣU_i` belongs to NP](part-02/two-processor-unit-chains-late-jobs-mem.md)
- [SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS `P2|chains;p_i=1|ΣU_i`](part-02/sat-dec-poly-many-one-red-two-processor-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `pqr_nop` (parallel machine problems without preemption), entry `P2|chains;p_i=1|ΣU_i, ΣT_i` (minimal NP-hard in the strong sense, justified by the single-machine problem).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single machine", European Journal of Operational Research 4 (1980), 270-275, doi:10.1016/0377-2217(80)90111-3, Theorem 1 (`1|chains, p_j = 1|ΣU_j`).
