# 3-COLORABILITY OF k-REGULAR HAMILTONIAN GRAPHS is NP-complete

For every natural number $k \ge 4$, the decision problem 3-COLORABILITY OF $k$-REGULAR HAMILTONIAN GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY on `k`-regular Hamiltonian graphs belongs to NP for every fixed `k ≥ 4`](three-colorability-regular-hamiltonian-m.md), and [SAT reduces to 3-COLORABILITY on `k`-regular Hamiltonian graphs for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-three-colorabi-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF k-REGULAR HAMILTONIAN GRAPHS as a decision problem](three-colorability-regular-hamiltonian-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY on `k`-regular Hamiltonian graphs belongs to NP for every fixed `k ≥ 4`](three-colorability-regular-hamiltonian-m.md)
- [SAT reduces to 3-COLORABILITY on `k`-regular Hamiltonian graphs for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-three-colorabi-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the parent problem).
- H. Fleischner and G. Sabidussi, "3-colorability of 4-regular Hamiltonian graphs", Journal of Graph Theory 42(2) (2003), 125-140, doi:10.1002/jgt.10079 (the case $k = 4$).
- D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische Universität Berlin (2019), Theorem 4.9 (the case $k = 4$, attributed to Fleischner and Sabidussi) and Theorem 4.10 (every fixed $k \ge 4$).
- ISGCI, *Information System on Graph Classes and their Inclusions*, classes 4-regular ∩ hamiltonian (gc_1318) and 5-regular ∩ hamiltonian (gc_1317), problem 3-Colourability: NP-complete.
