# HAMILTONIAN CIRCUIT ON LOCALLY CONNECTED GRAPHS OF MAXIMUM DEGREE 7 is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON LOCALLY CONNECTED GRAPHS OF MAXIMUM DEGREE 7 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7 belongs to NP](locally-connected-hamiltonian-circuit-me.md), and [SAT reduces to HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7](sat-dec-poly-many-one-red-locally-connec.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON LOCALLY CONNECTED GRAPHS OF MAXIMUM DEGREE 7 as a decision problem](locally-connected-hamiltonian-circuit-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7 belongs to NP](locally-connected-hamiltonian-circuit-me.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7](sat-dec-poly-many-one-red-locally-connec.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
- V. S. Gordon, Y. L. Orlovich, C. N. Potts and V. A. Strusevich, "Hamiltonian properties of locally connected graphs with bounded vertex degree", Discrete Applied Mathematics 159 (2011), 1759-1774, doi:10.1016/j.dam.2010.10.005.
