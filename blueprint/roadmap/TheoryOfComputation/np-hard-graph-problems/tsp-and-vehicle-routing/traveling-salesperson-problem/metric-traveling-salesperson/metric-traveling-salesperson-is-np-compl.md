# METRIC TRAVELING SALESPERSON is NP-complete

The decision problem [METRIC TRAVELING SALESPERSON](metric-traveling-salesperson-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC TRAVELING SALESPERSON belongs to NP](metric-traveling-salesperson-mem-np.md), and [SAT reduces to METRIC TRAVELING SALESPERSON](sat-dec-poly-many-one-red-metric-traveli-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Metric Traveling Salesperson Dec](metric-traveling-salesperson-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC TRAVELING SALESPERSON belongs to NP](metric-traveling-salesperson-mem-np.md)
- [SAT reduces to METRIC TRAVELING SALESPERSON](sat-dec-poly-many-one-red-metric-traveli-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND22] TRAVELING SALESMAN, comment: "Remains NP-complete even if d(cᵢ, cⱼ) ∈ {1, 2} for all cᵢ, cⱼ ∈ C" (transformation from HAMILTONIAN CIRCUIT).
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), MINIMUM METRIC TRAVELING SALESPERSON PROBLEM.
