# HAMILTONIAN CIRCUIT on line graphs of bipartite graphs is NP-complete

The HAMILTONIAN CIRCUIT on line graphs of bipartite graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on line graphs of bipartite graphs belongs to NP](bipartite-line-graph-hamiltonian-circuit-2-2.md), and [SAT reduces to HAMILTONIAN CIRCUIT on line graphs of bipartite graphs](sat-dec-poly-many-one-red-bipartite-line.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT on line graphs of bipartite graphs as a decision problem](bipartite-line-graph-hamiltonian-circuit.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on line graphs of bipartite graphs belongs to NP](bipartite-line-graph-hamiltonian-circuit-2-2.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on line graphs of bipartite graphs](sat-dec-poly-many-one-red-bipartite-line.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT (comment (1): NP-complete for cubic graphs, from M. R. Garey, D. S. Johnson and R. E. Tarjan, "The planar Hamiltonian circuit problem is NP-complete", SIAM Journal on Computing 5 (1976), 704-714, doi:10.1137/0205049).
- T.-H. Lai and S.-S. Wei, "The edge Hamiltonian path problem is NP-complete for bipartite graphs", Information Processing Letters 46 (1993), 21-26, doi:10.1016/0020-0190(93)90191-B.
