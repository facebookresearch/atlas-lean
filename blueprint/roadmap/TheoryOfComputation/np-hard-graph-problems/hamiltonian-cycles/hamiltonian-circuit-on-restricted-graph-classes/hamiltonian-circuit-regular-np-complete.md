# HAMILTONIAN CIRCUIT ON k-REGULAR GRAPHS is NP-complete

For every natural number $k \ge 4$, the decision problem HAMILTONIAN CIRCUIT ON $k$-REGULAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on `k`-regular graphs belongs to NP for every fixed `k ≥ 4`](hamiltonian-circuit-regular-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT on `k`-regular graphs for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-hamiltonian-ci-11.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON k-REGULAR GRAPHS as a decision problem](hamiltonian-circuit-regular-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on `k`-regular graphs belongs to NP for every fixed `k ≥ 4`](hamiltonian-circuit-regular-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on `k`-regular graphs for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-hamiltonian-ci-11.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Picouleau, "Complexity of the Hamiltonian cycle in regular graph problem", Theoretical Computer Science 131(2) (1994), 463-473, doi:10.1016/0304-3975(94)90185-6 (abstract: "for any fixed k > 3, deciding whether a k-regular graph has a hamiltonian cycle (or path) is a NP-complete problem").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT (the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, classes "4-regular" (gc_1101) and "5-regular" (gc_1104), problem Hamiltonian cycle: NP-complete, with the reference to Picouleau (1994).
