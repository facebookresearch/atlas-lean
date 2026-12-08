# UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 is NP-complete

The decision problem UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 belongs to NP](unrelated-machines-makespan-two-mem-np.md), and [SAT reduces to UNRELATED PARALLEL MACHINES WITH MAKESPAN 2](sat-dec-poly-many-one-red-unrelated-mach.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 as a decision problem](unrelated-machines-makespan-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 belongs to NP](unrelated-machines-makespan-two-mem-np.md)
- [SAT reduces to UNRELATED PARALLEL MACHINES WITH MAKESPAN 2](sat-dec-poly-many-one-red-unrelated-mach.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. K. Lenstra, D. B. Shmoys and É. Tardos, "Approximation algorithms for scheduling unrelated parallel machines", Mathematical Programming 46 (1990), 259-271, doi:10.1007/BF01585745, Theorem 5 ("For the minimum makespan problem on unrelated parallel machines, the question of deciding if there exists a schedule with makespan at most 2 is NP-complete"; read in the CWI report OS-R8714, 1987, of the same title).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING (the identical machine version).
