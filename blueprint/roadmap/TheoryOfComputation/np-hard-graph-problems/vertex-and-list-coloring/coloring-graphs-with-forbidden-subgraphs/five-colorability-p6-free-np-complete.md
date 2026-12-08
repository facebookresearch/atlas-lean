# 5-COLORABILITY OF P6-FREE GRAPHS is NP-complete

The decision problem 5-COLORABILITY OF $P_6$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [5-COLORABILITY OF P6-FREE GRAPHS belongs to NP](five-colorability-p6-free-mem-np.md), and [SAT reduces to 5-COLORABILITY OF P6-FREE GRAPHS](sat-dec-poly-many-one-red-five-colorabil.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [5-COLORABILITY OF P6-FREE GRAPHS as a decision problem](five-colorability-p6-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [5-COLORABILITY OF P6-FREE GRAPHS belongs to NP](five-colorability-p6-free-mem-np.md)
- [SAT reduces to 5-COLORABILITY OF P6-FREE GRAPHS](sat-dec-poly-many-one-red-five-colorabil.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- S. Huang, "Improved complexity results on k-coloring P_t-free graphs", European Journal of Combinatorics 51 (2016), 336-346, doi:10.1016/j.ejc.2015.06.005.
