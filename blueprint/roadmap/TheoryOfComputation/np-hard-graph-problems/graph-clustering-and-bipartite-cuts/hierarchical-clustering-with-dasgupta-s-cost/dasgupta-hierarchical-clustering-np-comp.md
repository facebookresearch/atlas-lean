# HIERARCHICAL CLUSTERING with Dasgupta's cost is NP-complete

The HIERARCHICAL CLUSTERING with Dasgupta's cost decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HIERARCHICAL CLUSTERING with Dasgupta's cost belongs to NP](dasgupta-hierarchical-clustering-mem-np.md), and [SAT reduces to HIERARCHICAL CLUSTERING with Dasgupta's cost](sat-dec-poly-many-one-red-dasgupta-hiera.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HIERARCHICAL CLUSTERING with Dasgupta's cost as a decision problem](dasgupta-hierarchical-clustering-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HIERARCHICAL CLUSTERING with Dasgupta's cost belongs to NP](dasgupta-hierarchical-clustering-mem-np.md)
- [SAT reduces to HIERARCHICAL CLUSTERING with Dasgupta's cost](sat-dec-poly-many-one-red-dasgupta-hiera.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Dasgupta, "A cost function for similarity-based hierarchical clustering", Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016), 118-127, doi:10.1145/2897518.2897527 (arXiv:1510.05043), Section 2 (the cost function) and Section 4 (NP-hardness of finding a tree of minimum cost).
