# GRAPH GRUNDY NUMBERING is NP-complete

The decision problem GRAPH GRUNDY NUMBERING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH GRUNDY NUMBERING belongs to NP](graph-grundy-numbering-mem-np.md), and [SAT reduces to GRAPH GRUNDY NUMBERING](sat-dec-poly-many-one-red-graph-grundy-n.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH GRUNDY NUMBERING as a decision problem](graph-grundy-numbering-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH GRUNDY NUMBERING belongs to NP](graph-grundy-numbering-mem-np.md)
- [SAT reduces to GRAPH GRUNDY NUMBERING](sat-dec-poly-many-one-red-graph-grundy-n.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT56] GRAPH GRUNDY NUMBERING.
- J. van Leeuwen, "Having a Grundy-numbering is NP-complete", Report No. 207, Computer Science Department, Pennsylvania State University (1976).
- A. S. Fraenkel, "Planar kernel and Grundy with d ≤ 3, d_out ≤ 2, d_in ≤ 2 are NP-complete", Discrete Applied Mathematics 3 (1981), 257-262, doi:10.1016/0166-218X(81)90003-2.
