# CLIQUE ON HAMILTONIAN GRAPHS is NP-complete

The decision problem CLIQUE ON HAMILTONIAN GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE on Hamiltonian graphs belongs to NP](../part-09/clique-hamiltonian-mem-np.md), and [CLIQUE reduces to CLIQUE on Hamiltonian graphs](../part-09/clique-dec-poly-many-one-red-clique-hami.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE ON HAMILTONIAN GRAPHS as a decision problem](clique-hamiltonian-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE on Hamiltonian graphs belongs to NP](../part-09/clique-hamiltonian-mem-np.md)
- [CLIQUE reduces to CLIQUE on Hamiltonian graphs](../part-09/clique-dec-poly-many-one-red-clique-hami.md)
- [CLIQUE is NP-complete](clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE (the parent problem).
- D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische Universität Berlin (2019), https://fpt.akt.tu-berlin.de/publications/theses/BA-Cavallaro.pdf, Theorem 6.2 and Lemma 6.3 (stated there with the Hamiltonian cycle given; the reduction outputs Hamiltonian graphs, so it also applies when the cycle is not part of the instance).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "hamiltonian" (gc_1092), problem Clique: NP-complete.
