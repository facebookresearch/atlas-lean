# GEOMETRIC TRAVELING SALESMAN is NP-complete in the `L∞` metric

The decision problem [GEOMETRIC TRAVELING SALESMAN](geometric-traveling-salesman-linfinity-d.md) in the $L_\infty$ metric belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GEOMETRIC TRAVELING SALESMAN belongs to NP in the `L∞` metric](geometric-traveling-salesman-linfinity-m.md), and [SAT reduces to GEOMETRIC TRAVELING SALESMAN in the `L∞` metric](sat-dec-poly-many-one-red-geometric-trav.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Geometric Traveling Salesman LInfinity Dec](geometric-traveling-salesman-linfinity-d.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GEOMETRIC TRAVELING SALESMAN belongs to NP in the `L∞` metric](geometric-traveling-salesman-linfinity-m.md)
- [SAT reduces to GEOMETRIC TRAVELING SALESMAN in the `L∞` metric](sat-dec-poly-many-one-red-geometric-trav.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND23] GEOMETRIC TRAVELING SALESMAN, comment.
- M. R. Garey, R. L. Graham and D. S. Johnson, "Some NP-complete geometric problems", Proceedings of the 8th Annual ACM Symposium on Theory of Computing (STOC 1976), 10-22, doi:10.1145/800113.803626 (the `L₁` case).
