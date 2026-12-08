# GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds is NP-complete

The decision problem GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds belongs to NP](planar-grundy-numbering-degree-bounded-m.md), and [SAT reduces to GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds](sat-dec-poly-many-one-red-planar-grundy.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds as a decision problem](planar-grundy-numbering-degree-bounded-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds belongs to NP](planar-grundy-numbering-degree-bounded-m.md)
- [SAT reduces to GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds](sat-dec-poly-many-one-red-planar-grundy.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT56].
- A. S. Fraenkel, "Planar kernel and Grundy with d ≤ 3, dout ≤ 2, din ≤ 2 are NP-complete", Discrete Applied Mathematics 3 (1981), 257-262, doi:10.1016/0166-218X(81)90003-2.
