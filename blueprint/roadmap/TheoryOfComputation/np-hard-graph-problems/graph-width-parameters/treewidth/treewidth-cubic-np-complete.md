# TREEWIDTH ON CUBIC GRAPHS is NP-complete

The decision problem TREEWIDTH ON CUBIC GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREEWIDTH OF CUBIC GRAPHS belongs to NP](treewidth-cubic-mem-np.md), and [SAT reduces to TREEWIDTH OF CUBIC GRAPHS](sat-dec-poly-many-one-red-treewidth-cubi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TREEWIDTH ON CUBIC GRAPHS as a decision problem](treewidth-cubic-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREEWIDTH OF CUBIC GRAPHS belongs to NP](treewidth-cubic-mem-np.md)
- [SAT reduces to TREEWIDTH OF CUBIC GRAPHS](sat-dec-poly-many-one-red-treewidth-cubi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey and O. Suchý, "Treewidth is NP-complete on cubic graphs", Electronic Journal of Combinatorics 32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031, "Treewidth is NP-complete on cubic graphs (and related results)", Theorem 4.1: "Treewidth is NP-complete on regular graphs of degree 3").
