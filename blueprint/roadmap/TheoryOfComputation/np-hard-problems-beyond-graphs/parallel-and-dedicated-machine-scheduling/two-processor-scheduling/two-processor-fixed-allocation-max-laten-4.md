# TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS is NP-complete

The decision problem TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS (`P2|fixᵢ|L_max`) belongs to NP](two-processor-fixed-allocation-max-laten-4-2.md), and [SAT reduces to TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS (`P2|fixᵢ|L_max`)](sat-dec-poly-many-one-red-two-processor-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS as a decision problem](two-processor-fixed-allocation-max-laten-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS (`P2|fixᵢ|L_max`) belongs to NP](two-processor-fixed-allocation-max-laten-4-2.md)
- [SAT reduces to TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS (`P2|fixᵢ|L_max`)](sat-dec-poly-many-one-red-two-processor-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272, doi:10.1016/0166-218X(94)90012-4, Theorem 2.8 (`P2|fixⱼ, rⱼ|C_max`).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Table 11.2 (`MPT2||L_max`, NP-hard in the strong sense, Hoogeveen et al.).
