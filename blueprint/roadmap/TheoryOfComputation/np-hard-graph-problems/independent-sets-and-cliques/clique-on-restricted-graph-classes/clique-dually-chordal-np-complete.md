# CLIQUE on dually chordal graphs is NP-complete

The CLIQUE on dually chordal graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE on dually chordal graphs belongs to NP](clique-dually-chordal-mem-np.md), and [SAT reduces to CLIQUE on dually chordal graphs](sat-dec-poly-many-one-red-clique-dually.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE on dually chordal graphs as a decision problem](clique-dually-chordal-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE on dually chordal graphs belongs to NP](clique-dually-chordal-mem-np.md)
- [SAT reduces to CLIQUE on dually chordal graphs](sat-dec-poly-many-one-red-clique-dually.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE (the parent problem).
- A. Brandstädt, V. D. Chepoi and F. F. Dragan, "The algorithmic use of hypertree structure and maximum neighbourhood orderings", Discrete Applied Mathematics 82(1-3) (1998), 43-77, doi:10.1016/s0166-218x(97)00125-x (cited by Wikipedia, "Dually chordal graph", for this result).
- A. Leitert, "3-Colourability of dually chordal graphs in linear time", arXiv:1206.0233 (2012), Section 3 (adding a universal vertex makes any graph dually chordal, which reduces several NP-complete problems to dually chordal graphs; the idea is credited to Brandstädt et al.).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class gc_185 (dually chordal), problem Clique: NP-complete (note ref_1504: the universal-vertex reduction, communicated by V. Santos).
