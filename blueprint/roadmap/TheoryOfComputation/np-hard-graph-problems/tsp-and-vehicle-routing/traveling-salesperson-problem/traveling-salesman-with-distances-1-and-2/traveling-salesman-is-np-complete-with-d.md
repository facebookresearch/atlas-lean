# TRAVELING SALESMAN is NP-complete with distances 1 and 2

The decision problem [TRAVELING SALESMAN](traveling-salesman-distances-one-two-dec.md), with distances 1 and 2, that is, restricted to instances in which the distance between any two distinct cities is $1$ or $2$, belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TRAVELING SALESMAN belongs to NP with distances 1 and 2](traveling-salesman-distances-one-two-mem.md), and [SAT reduces to TRAVELING SALESMAN with distances 1 and 2](sat-dec-poly-many-one-red-traveling-sale.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Traveling Salesman Distances One Two Dec](traveling-salesman-distances-one-two-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TRAVELING SALESMAN belongs to NP with distances 1 and 2](traveling-salesman-distances-one-two-mem.md)
- [SAT reduces to TRAVELING SALESMAN with distances 1 and 2](sat-dec-poly-many-one-red-traveling-sale.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND22] TRAVELING SALESMAN, comment.
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (HAMILTONIAN CIRCUIT).
- C. H. Papadimitriou and M. Yannakakis, "The traveling salesman problem with distances one and two", Mathematics of Operations Research 18 (1993), 1-11, doi:10.1287/moor.18.1.1.
