# TWO-PROCESSOR UNIT TASKS WITH SIZES AND CHAINS, MAXIMUM LATENESS is NP-complete

The decision problem TWO-PROCESSOR UNIT TASKS WITH SIZES AND CHAINS, MAXIMUM LATENESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max` belongs to NP](two-processor-unit-size-chains-max-laten-4-2.md), and [SAT reduces to MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max`](sat-dec-poly-many-one-red-two-processor-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT TASKS WITH SIZES AND CHAINS, MAXIMUM LATENESS as a decision problem](two-processor-unit-size-chains-max-laten-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max` belongs to NP](two-processor-unit-size-chains-max-laten-4-2.md)
- [SAT reduces to MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max`](sat-dec-poly-many-one-red-two-processor-7.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, S. Knust, D. Roper and Y. Zinder, "Scheduling UET task systems with concurrency on two parallel identical processors", Mathematical Methods of Operations Research 52 (2000), 369-387, doi:10.1007/s001860000089.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Multiprocessor task problems with parallel processors" (`P2|chains;p_i=1;size_i|L_max`, minimal NP-hard in the strong sense, citing Brucker et al. 2000; the class page defines the model: each task `i` requires `size_i` of the `m` identical processors during its processing).
