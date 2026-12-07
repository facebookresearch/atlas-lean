# HAMILTONIAN CIRCUIT ON GRAPHS WITHOUT A SUBDIVIDED K_{3,3} is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON GRAPHS WITHOUT A SUBDIVIDED $K_{3,3}$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT for K₃,₃-free graphs belongs to NP](hamiltonian-circuit-k33-free-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT for K₃,₃-free graphs](sat-dec-poly-many-one-red-hamiltonian-ci-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON GRAPHS WITHOUT A SUBDIVIDED K_{3,3} as a decision problem](hamiltonian-circuit-k33-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT for K₃,₃-free graphs belongs to NP](hamiltonian-circuit-k33-free-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT for K₃,₃-free graphs](sat-dec-poly-many-one-red-hamiltonian-ci-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, comment: remains NP-complete if `G` is planar, cubic, 3-connected, and has no face with fewer than 5 edges.
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row "K3,3-free", column HAMILTONIAN CIRCUIT).
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1 (row K3,3-FREE*, column HAM CIR: "N [GJ]").
