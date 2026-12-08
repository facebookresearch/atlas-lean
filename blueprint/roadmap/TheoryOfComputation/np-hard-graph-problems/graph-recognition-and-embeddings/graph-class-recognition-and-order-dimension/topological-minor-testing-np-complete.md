# TOPOLOGICAL MINOR TESTING is NP-complete

The decision problem TOPOLOGICAL MINOR TESTING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOPOLOGICAL MINOR TESTING belongs to NP](part-02/topological-minor-testing-mem-np.md), and [SAT reduces to TOPOLOGICAL MINOR TESTING](part-02/sat-dec-poly-many-one-red-topological-mi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Topological Minor Testing Dec](topological-minor-testing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TOPOLOGICAL MINOR TESTING belongs to NP](part-02/topological-minor-testing-mem-np.md)
- [SAT reduces to TOPOLOGICAL MINOR TESTING](part-02/sat-dec-poly-many-one-red-topological-mi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN2] SUBGRAPH HOMEOMORPHISM (FOR A FIXED GRAPH H), p. 285, comment: "If H is allowed to vary as part of the instance, the problem is NP-complete, since it contains HAMILTONIAN CIRCUIT as a special case".
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (HAMILTONIAN CIRCUIT, Garey and Johnson's [GT37]).
