# 3-COLORABILITY OF MONOPOLAR GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF MONOPOLAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF MONOPOLAR GRAPHS belongs to NP](three-colorability-monopolar-mem-np.md), and [3SAT reduces to 3-COLORABILITY OF MONOPOLAR GRAPHS](sat3-dec-poly-many-one-red-three-colorab.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF MONOPOLAR GRAPHS as a decision problem](three-colorability-monopolar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF MONOPOLAR GRAPHS belongs to NP](three-colorability-monopolar-mem-np.md)
- [3SAT reduces to 3-COLORABILITY OF MONOPOLAR GRAPHS](sat3-dec-poly-many-one-red-three-colorab.md)
- [3SAT is NP-complete](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Barbato and D. Bezzi, "Monopolar graphs: complexity of computing classical graph parameters", Discrete Applied Mathematics 291 (2021), 277-285, doi:10.1016/j.dam.2020.12.023 (Section 2.1, Proposition 2.8 in the authors' version: "The 3-Colorability problem on monopolar graphs is NP-complete.").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "monopolar" (gc_1272), problem 3-Colourability: NP-complete, with the reference to Barbato and Bezzi (2021).
