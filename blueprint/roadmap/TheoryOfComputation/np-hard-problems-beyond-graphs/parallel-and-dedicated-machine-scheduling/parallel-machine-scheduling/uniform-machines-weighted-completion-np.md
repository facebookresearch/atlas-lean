# UNIFORM MACHINES, WEIGHTED COMPLETION TIME is NP-complete

For every natural number $m_0 \ge 2$, the decision problem UNIFORM MACHINES, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time (`Qm||Σw_iC_i`), belongs to NP for every fixed number `m ≥ 2` of machines](part-02/uniform-machines-weighted-completion-mem.md), and [SAT reduces to UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time (`Qm||Σw_iC_i`), for every fixed number `m ≥ 2` of machines](part-02/sat-dec-poly-many-one-red-uniform-machin-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIFORM MACHINES, WEIGHTED COMPLETION TIME as a decision problem](uniform-machines-weighted-completion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time (`Qm||Σw_iC_i`), belongs to NP for every fixed number `m ≥ 2` of machines](part-02/uniform-machines-weighted-completion-mem.md)
- [SAT reduces to UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time (`Qm||Σw_iC_i`), for every fixed number `m ≥ 2` of machines](part-02/sat-dec-poly-many-one-red-uniform-machin-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel machine problems without preemption" (`Qm||Σw_iC_i` maximal pseudopolynomially solvable, citing Lawler, Lenstra, Rinnooy Kan and Shmoys (1989); `P2||Σw_iC_i` minimal NP-hard, citing Bruno et al. (1974)).
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 3(b) (PARTITION reduces to `P2||Σw_iC_i`).
- J. Bruno, E. G. Coffman, Jr. and R. Sethi, "Scheduling independent tasks to reduce mean finishing time", Communications of the ACM 17 (1974), 382-387, doi:10.1145/361011.361064.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS13] SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (comment: remains NP-complete for `m = 2`).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 1 (notation).
