# EVEN LENGTH PATH (directed) is NP-complete

The decision problem EVEN LENGTH PATH (directed) belongs to NP, and every decision problem in NP
has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EVEN LENGTH PATH (directed) belongs to NP](even-length-path-mem-np.md), and [SAT reduces to EVEN LENGTH PATH (directed)](sat-dec-poly-many-one-red-even-length-pa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EVEN LENGTH PATH (directed) as a decision problem](even-length-path-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EVEN LENGTH PATH (directed) belongs to NP](even-length-path-mem-np.md)
- [SAT reduces to EVEN LENGTH PATH (directed)](sat-dec-poly-many-one-red-even-length-pa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3 (1982), 381-395, doi:10.1016/0196-6774(82)90032-3 (problem [3] EVEN LENGTH PATH).
- A. S. LaPaugh and C. H. Papadimitriou, "The even-path problem for graphs and digraphs", Networks 14 (1984), 507-513, doi:10.1002/net.3230140403.
