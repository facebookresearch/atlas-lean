# INTEGRAL FLOW WITH HOMOLOGOUS ARCS is NP-complete

The decision problem INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP](integral-flow-homologous-arcs-mem-np.md), and [SAT reduces to INTEGRAL FLOW WITH HOMOLOGOUS ARCS](sat-dec-poly-many-one-red-integral-flow-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTEGRAL FLOW WITH HOMOLOGOUS ARCS as a decision problem](integral-flow-homologous-arcs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP](integral-flow-homologous-arcs-mem-np.md)
- [SAT reduces to INTEGRAL FLOW WITH HOMOLOGOUS ARCS](sat-dec-poly-many-one-red-integral-flow-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND35] INTEGRAL FLOW WITH HOMOLOGOUS ARCS.
- S. Sahni, "Computationally related problems", SIAM Journal on Computing 3 (1974), 262-279, doi:10.1137/0203021 (Problem N(iii), Theorem 2.2).
