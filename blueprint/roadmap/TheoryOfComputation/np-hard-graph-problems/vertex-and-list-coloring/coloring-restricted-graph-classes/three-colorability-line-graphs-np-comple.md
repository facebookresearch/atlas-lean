# 3-COLORABILITY OF LINE GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF LINE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF LINE GRAPHS belongs to NP](three-colorability-line-graphs-mem-np.md), and [SAT reduces to 3-COLORABILITY OF LINE GRAPHS](sat-dec-poly-many-one-red-three-colorabi-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF LINE GRAPHS as a decision problem](three-colorability-line-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF LINE GRAPHS belongs to NP](three-colorability-line-graphs-mem-np.md)
- [SAT reduces to 3-COLORABILITY OF LINE GRAPHS](sat-dec-poly-many-one-red-three-colorabi-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- I. Holyer, "The NP-completeness of edge-coloring", SIAM Journal on Computing 10(4) (1981), 718-720, doi:10.1137/0210055 (deciding whether a cubic graph has chromatic index 3 is NP-complete; a proper 3-edge-coloring of a graph $H$ is a proper 3-coloring of its line graph).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the parent problem), and [OPEN5] CHROMATIC INDEX.
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "line" (gc_249), problem 3-Colourability: NP-complete, with the reference to Holyer (1981).
