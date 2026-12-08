# INDEPENDENT SET ON PLANAR k-REGULAR HAMILTONIAN GRAPHS is NP-complete

For $k = 4$ and for $k = 5$, the decision problem INDEPENDENT SET ON PLANAR $k$-REGULAR HAMILTONIAN GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT SET on planar `k`-regular Hamiltonian graphs belongs to NP for `k = 4` and `k = 5`](independent-set-planar-regular-hamiltoni-2-2.md), and [SAT reduces to INDEPENDENT SET on planar `k`-regular Hamiltonian graphs for `k = 4` and `k = 5`](sat-dec-poly-many-one-red-independent-se-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT SET ON PLANAR k-REGULAR HAMILTONIAN GRAPHS as a decision problem](independent-set-planar-regular-hamiltoni.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT SET on planar `k`-regular Hamiltonian graphs belongs to NP for `k = 4` and `k = 5`](independent-set-planar-regular-hamiltoni-2-2.md)
- [SAT reduces to INDEPENDENT SET on planar `k`-regular Hamiltonian graphs for `k = 4` and `k = 5`](sat-dec-poly-many-one-red-independent-se-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET (the parent problem).
- H. Fleischner, G. Sabidussi and V. I. Sarvanov, "Maximum independent sets in 3- and 4-regular Hamiltonian graphs", Discrete Mathematics 310(20) (2010), 2742-2749, doi:10.1016/j.disc.2010.05.028 (`k = 4`; Proposition 4.3 as cited by Cavallaro).
- D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische Universität Berlin (2019), https://fpt.akt.tu-berlin.de/publications/theses/BA-Cavallaro.pdf, Theorem 5.7 (`k = 4`, attributed to Fleischner, Sabidussi and Sarvanov) and Theorem 5.8 (`k = 5`).
- ISGCI, *Information System on Graph Classes and their Inclusions*, classes "4-regular ∩ hamiltonian ∩ planar" (gc_1315) and "5-regular ∩ hamiltonian ∩ planar" (gc_1320), problem Independent set: NP-complete.
