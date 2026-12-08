# 3-COLORABILITY OF B0-CPG GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF $B_0$-CPG GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF B0-CPG GRAPHS belongs to NP](three-colorability-b0-cpg-mem-np.md), and [SAT reduces to 3-COLORABILITY OF B0-CPG GRAPHS](sat-dec-poly-many-one-red-three-colorabi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF B0-CPG GRAPHS as a decision problem](three-colorability-b0-cpgdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF B0-CPG GRAPHS belongs to NP](three-colorability-b0-cpg-mem-np.md)
- [SAT reduces to 3-COLORABILITY OF B0-CPG GRAPHS](sat-dec-poly-many-one-red-three-colorabi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY, the problem restricted here.
- Z. Deniz, E. Galby, A. Munaro and B. Ries, "On contact graphs of paths on a grid", Graph Drawing and Network Visualization (GD 2018), Lecture Notes in Computer Science 11282 (2018), 317-330, doi:10.1007/978-3-030-04414-5_22, Theorem 5 (arXiv:1803.03468).
