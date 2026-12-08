# TWO-PROCESSOR SCHEDULING WITH TASK SIZES, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO-PROCESSOR SCHEDULING WITH TASK SIZES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i` belongs to NP](two-processor-task-size-total-completion-4-2.md), and [SAT reduces to TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i`](sat-dec-poly-many-one-red-two-processor-14.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR SCHEDULING WITH TASK SIZES, TOTAL COMPLETION TIME as a decision problem](two-processor-task-size-total-completion-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i` belongs to NP](two-processor-task-size-total-completion-4-2.md)
- [SAT reduces to TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i`](sat-dec-poly-many-one-red-two-processor-14.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C.-Y. Lee and X. Cai, "Scheduling one and two-processor tasks on two parallel processors", IIE Transactions 31 (1999), 445-455, doi:10.1080/07408179908969847 (only the abstract was available).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `pmpt_nop` (multiprocessor tasks on parallel processors, without preemption), entry `P2|size_i|ΣC_i` (minimal NP-hard, citing Lee and Cai 1999).
- K. Jansen and K. Kahler, "On the complexity of scheduling problems with a fixed number of parallel identical machines", Lecture Notes in Computer Science, Springer, 192-206, doi:10.1007/978-3-031-23101-8_13 (records that Lee and Cai proved `P2|size|ΣC_j` NP-hard and that its strong NP-hardness is open).
