# METRIC BOTTLENECK WANDERING SALESPERSON is NP-complete

The decision problem [METRIC BOTTLENECK WANDERING SALESPERSON](metric-bottleneck-wandering-salesperson-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC BOTTLENECK WANDERING SALESPERSON belongs to NP](metric-bottleneck-wandering-salesperson-4.md), and [SAT reduces to METRIC BOTTLENECK WANDERING SALESPERSON](sat-dec-poly-many-one-red-metric-bottlen.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Metric Bottleneck Wandering Salesperson Dec](metric-bottleneck-wandering-salesperson-3.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC BOTTLENECK WANDERING SALESPERSON belongs to NP](metric-bottleneck-wandering-salesperson-4.md)
- [SAT reduces to METRIC BOTTLENECK WANDERING SALESPERSON](sat-dec-poly-many-one-red-metric-bottlen.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), entry MINIMUM METRIC BOTTLENECK WANDERING SALESPERSON PROBLEM.
- D. S. Hochbaum and D. B. Shmoys, "A unified approach to approximation algorithms for bottleneck problems", Journal of the ACM 33 (1986), 533-550, doi:10.1145/5925.5933 (approximable within 2, not within `2 - ε` unless P = NP).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH BETWEEN TWO POINTS (the special case with distances 1 and 2 described below); the tour version is [ND24] BOTTLENECK TRAVELING SALESMAN.
