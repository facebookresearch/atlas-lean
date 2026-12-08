# MAXIMUM AGREEMENT SUBTREE for three trees is NP-complete

The decision problem MAXIMUM AGREEMENT SUBTREE for three trees belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM AGREEMENT SUBTREE for three trees belongs to NP](maximum-agreement-subtree-three-trees-me.md), and [SAT reduces to MAXIMUM AGREEMENT SUBTREE for three trees](sat-dec-poly-many-one-red-maximum-agreem.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM AGREEMENT SUBTREE for three trees as a decision problem](maximum-agreement-subtree-three-trees-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM AGREEMENT SUBTREE for three trees belongs to NP](maximum-agreement-subtree-three-trees-me.md)
- [SAT reduces to MAXIMUM AGREEMENT SUBTREE for three trees](sat-dec-poly-many-one-red-maximum-agreem.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Amir and D. Keselman, "Maximum agreement subtree in a set of evolutionary trees: metrics and efficient algorithms", SIAM Journal on Computing 26(6) (1997), 1656-1669, doi:10.1137/S0097539794269461 (the maximum homeomorphic agreement subtree problem is NP-complete for three trees with unbounded degrees).
- C. Semple and M. Steel, *Phylogenetics*, Oxford University Press (2003), Section 3.5 (rooted phylogenetic trees correspond to their cluster systems, the hierarchies).
