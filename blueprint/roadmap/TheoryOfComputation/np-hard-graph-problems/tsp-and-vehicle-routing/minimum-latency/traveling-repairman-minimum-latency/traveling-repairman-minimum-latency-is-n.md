# TRAVELING REPAIRMAN (MINIMUM LATENCY) is NP-complete

The decision problem [TRAVELING REPAIRMAN (MINIMUM LATENCY)](traveling-repairman-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TRAVELING REPAIRMAN (MINIMUM LATENCY) belongs to NP](traveling-repairman-mem-np.md), and [SAT reduces to TRAVELING REPAIRMAN (MINIMUM LATENCY)](sat-dec-poly-many-one-red-traveling-repa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Traveling Repairman Dec](traveling-repairman-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TRAVELING REPAIRMAN (MINIMUM LATENCY) belongs to NP](traveling-repairman-mem-np.md)
- [SAT reduces to TRAVELING REPAIRMAN (MINIMUM LATENCY)](sat-dec-poly-many-one-red-traveling-repa.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- F. Afrati, S. Cosmadakis, C. H. Papadimitriou, G. Papageorgiou, and N. Papakostantinou, "The complexity of the travelling repairman problem", RAIRO Theoretical Informatics and Applications 20 (1986), 79-87, doi:10.1051/ita/1986200100791 (definition of the problem; NP-completeness of the general version, credited there to S. Sahni and T. Gonzalez, "P-complete approximation problems", Journal of the ACM 23 (1976), 555-565, doi:10.1145/321958.321975).
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM TRAVELING REPAIRMAN (metric instances).
- A. Blum, P. Chalasani, D. Coppersmith, B. Pulleyblank, P. Raghavan, and M. Sudan, "The minimum latency problem", Proc. 26th ACM Symposium on Theory of Computing (1994), 163-171, doi:10.1145/195058.195125 (NP-hard for points in the plane).
- R. Sitters, "The minimum latency problem is NP-hard for weighted trees", Integer Programming and Combinatorial Optimization (IPCO 2002), LNCS 2337, 230-239, doi:10.1007/3-540-47867-1_17.
