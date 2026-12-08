# TREEWIDTH ON HAMILTONIAN GRAPHS is NP-complete

The decision problem TREEWIDTH ON HAMILTONIAN GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREEWIDTH on Hamiltonian graphs belongs to NP](treewidth-hamiltonian-mem-np.md), and [SAT reduces to TREEWIDTH on Hamiltonian graphs](sat-dec-poly-many-one-red-treewidth-hami.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TREEWIDTH ON HAMILTONIAN GRAPHS as a decision problem](treewidth-hamiltonian-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREEWIDTH on Hamiltonian graphs belongs to NP](treewidth-hamiltonian-mem-np.md)
- [SAT reduces to TREEWIDTH on Hamiltonian graphs](sat-dec-poly-many-one-red-treewidth-hami.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische Universität Berlin (2019), https://fpt.akt.tu-berlin.de/publications/theses/BA-Cavallaro.pdf, Theorem 7.3.
- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree", SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024 (the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "hamiltonian" (gc_1092), problem treewidth: NP-complete.
