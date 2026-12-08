# UNIFORM MACHINES WITH RELEASE DATES, MAKESPAN is NP-complete

For every natural number $m_0 \ge 2$, the decision problem UNIFORM MACHINES WITH RELEASE DATES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIFORM PARALLEL MACHINE SCHEDULING with release dates (`Qm|r_i|C_max`) belongs to NP for every fixed number `m ≥ 2` of machines](part-02/uniform-machines-release-makespan-mem-np.md), and [SAT reduces to UNIFORM PARALLEL MACHINE SCHEDULING with release dates (`Qm|r_i|C_max`) for every fixed number `m ≥ 2` of machines](part-02/sat-dec-poly-many-one-red-uniform-machin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIFORM MACHINES WITH RELEASE DATES, MAKESPAN as a decision problem](uniform-machines-release-makespan-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIFORM PARALLEL MACHINE SCHEDULING with release dates (`Qm|r_i|C_max`) belongs to NP for every fixed number `m ≥ 2` of machines](part-02/uniform-machines-release-makespan-mem-np.md)
- [SAT reduces to UNIFORM PARALLEL MACHINE SCHEDULING with release dates (`Qm|r_i|C_max`) for every fixed number `m ≥ 2` of machines](part-02/sat-dec-poly-many-one-red-uniform-machin.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel machine problems without preemption" (`Qm|r_i|C_max` maximal pseudopolynomially solvable, citing Lawler, Lenstra, Rinnooy Kan and Shmoys (1989); `P2||C_max` minimal NP-hard, citing Lenstra et al. (1977)).
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 3(a) (PARTITION reduces to `P2||C_max`).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING (comment: remains NP-complete for `m = 2`).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 1 (notation).
