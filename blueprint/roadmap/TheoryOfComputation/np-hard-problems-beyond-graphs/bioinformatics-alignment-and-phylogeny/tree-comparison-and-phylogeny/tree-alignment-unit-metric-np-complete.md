# TREE ALIGNMENT (given phylogeny, unit metric) is NP-complete

The decision problem TREE ALIGNMENT (given phylogeny, unit metric) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREE ALIGNMENT (given phylogeny, unit metric) belongs to NP](tree-alignment-unit-metric-mem-np.md), and [SAT reduces to TREE ALIGNMENT (given phylogeny, unit metric)](sat-dec-poly-many-one-red-tree-alignment.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TREE ALIGNMENT (given phylogeny, unit metric) as a decision problem](tree-alignment-unit-metric-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREE ALIGNMENT (given phylogeny, unit metric) belongs to NP](tree-alignment-unit-metric-mem-np.md)
- [SAT reduces to TREE ALIGNMENT (given phylogeny, unit metric)](sat-dec-poly-many-one-red-tree-alignment.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- I. Elias, "Settling the intractability of multiple alignment", Journal of Computational Biology 13(7) (2006), 1323-1339, doi:10.1089/cmb.2006.13.1323.
