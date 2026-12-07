# GRAPH COLORING ON DUALLY CHORDAL GRAPHS is NP-complete

The decision problem GRAPH COLORING ON DUALLY CHORDAL GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY on dually chordal graphs belongs to NP](graph-coloring-dually-chordal-mem-np.md), and [SAT reduces to GRAPH K-COLORABILITY on dually chordal graphs](sat-dec-poly-many-one-red-graph-coloring-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH COLORING ON DUALLY CHORDAL GRAPHS as a decision problem](graph-coloring-dually-chordal-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY on dually chordal graphs belongs to NP](graph-coloring-dually-chordal-mem-np.md)
- [SAT reduces to GRAPH K-COLORABILITY on dually chordal graphs](sat-dec-poly-many-one-red-graph-coloring-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER) (the parent problem).
- A. Leitert, "3-Colourability of dually chordal graphs in linear time", arXiv:1206.0233 (2012), Theorem 1 (4-COLOURABILITY is NP-complete for dually chordal graphs).
- A. Brandstädt, V. D. Chepoi and F. F. Dragan, "The algorithmic use of hypertree structure and maximum neighbourhood orderings", Discrete Applied Mathematics 82(1-3) (1998), 43-77, doi:10.1016/S0166-218X(97)00125-X (dually chordal graphs are recognized in linear time).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class gc_185 (dually chordal), problem Colourability: NP-complete.
