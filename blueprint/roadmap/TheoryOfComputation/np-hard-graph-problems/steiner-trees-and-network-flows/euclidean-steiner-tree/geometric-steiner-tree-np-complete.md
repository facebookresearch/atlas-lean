# GEOMETRIC STEINER TREE is NP-complete

The decision problem GEOMETRIC STEINER TREE belongs to NP, and every decision problem in NP has
a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GEOMETRIC STEINER TREE belongs to NP](geometric-steiner-tree-mem-np.md), and [SAT reduces to GEOMETRIC STEINER TREE](sat-dec-poly-many-one-red-geometric-stei.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GEOMETRIC STEINER TREE as a decision problem](geometric-steiner-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GEOMETRIC STEINER TREE belongs to NP](geometric-steiner-tree-mem-np.md)
- [SAT reduces to GEOMETRIC STEINER TREE](sat-dec-poly-many-one-red-geometric-stei.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND13] GEOMETRIC STEINER TREE.
- M. R. Garey, R. L. Graham, and D. S. Johnson, "The complexity of computing Steiner minimal trees", SIAM Journal on Applied Mathematics 32 (1977), 835-859, doi:10.1137/0132072.
