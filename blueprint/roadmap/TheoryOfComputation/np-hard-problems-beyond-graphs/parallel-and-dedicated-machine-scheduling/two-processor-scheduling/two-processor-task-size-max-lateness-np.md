# TWO-PROCESSOR SCHEDULING WITH TASK SIZES, MAXIMUM LATENESS is NP-complete

The decision problem TWO-PROCESSOR SCHEDULING WITH TASK SIZES, MAXIMUM LATENESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ONE- AND TWO-PROCESSOR TASKS ON TWO PROCESSORS, maximum lateness (`P2|size_i|Lmax`) belongs to NP](two-processor-task-size-max-lateness-mem.md), and [SAT reduces to ONE- AND TWO-PROCESSOR TASKS ON TWO PROCESSORS, maximum lateness (`P2|size_i|Lmax`)](sat-dec-poly-many-one-red-two-processor-12.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR SCHEDULING WITH TASK SIZES, MAXIMUM LATENESS as a decision problem](two-processor-task-size-max-lateness-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ONE- AND TWO-PROCESSOR TASKS ON TWO PROCESSORS, maximum lateness (`P2|size_i|Lmax`) belongs to NP](two-processor-task-size-max-lateness-mem.md)
- [SAT reduces to ONE- AND TWO-PROCESSOR TASKS ON TWO PROCESSORS, maximum lateness (`P2|size_i|Lmax`)](sat-dec-poly-many-one-red-two-processor-12.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C.-Y. Lee and X. Cai, "Scheduling one and two-processor tasks on two parallel processors", IIE Transactions 31 (1999), 445-455, doi:10.1080/07408179908969847 (Appendix).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Multiprocessor tasks on parallel processors" (`P2|size_i|L_max`, minimal NP-hard in the strong sense, citing Lee and Cai 1999).
