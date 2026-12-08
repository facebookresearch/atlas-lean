# SEQUENCING UNIT TASKS WITH PRECEDENCE TO MINIMIZE TOTAL TARDINESS is NP-complete

The decision problem SEQUENCING UNIT TASKS WITH PRECEDENCE TO MINIMIZE TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and unit tasks belongs to NP](part-02/precedence-unit-task-tardiness-mem-np.md), and [SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and unit tasks](part-02/sat-dec-poly-many-one-red-precedence-uni.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING UNIT TASKS WITH PRECEDENCE TO MINIMIZE TOTAL TARDINESS as a decision problem](precedence-unit-task-tardiness-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and unit tasks belongs to NP](part-02/precedence-unit-task-tardiness-mem-np.md)
- [SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and unit tasks](part-02/sat-dec-poly-many-one-red-precedence-uni.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS5] SEQUENCING TO MINIMIZE WEIGHTED TARDINESS (comment: if precedence constraints are added, the problem is NP-complete even with equal lengths and equal weights, credited to Lenstra and Rinnooy Kan 1978).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22 (`1|prec, pⱼ = 1|∑ Tⱼ`).
