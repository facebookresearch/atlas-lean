# INDUCED CYCLE is NP-complete

The decision problem INDUCED CYCLE belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDUCED CYCLE belongs to NP](induced-cycle-mem-np.md), and [SAT reduces to INDUCED CYCLE](sat-dec-poly-many-one-red-induced-cycle.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDUCED CYCLE as a decision problem](induced-cycle-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDUCED CYCLE belongs to NP](induced-cycle-mem-np.md)
- [SAT reduces to INDUCED CYCLE](sat-dec-poly-many-one-red-induced-cycle.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT23] INDUCED PATH, comment ("The same result holds for the variant in which 'simple path' is replaced by 'simple cycle'"), attributed to M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355.
- L. Cook and P. Seymour, "Detecting a long even hole", European Journal of Combinatorics 104 (2022), 103537, doi:10.1016/j.ejc.2022.103537, §1: with the length bound part of the input, detecting a hole (an induced cycle of length at least four) of at least that length is NP-complete, since it contains the Hamilton cycle problem: subdividing every edge of an $n$-vertex graph once gives a graph with a hole of length at least $2n$ exactly when the graph has a Hamilton cycle (the reduction is spelled out in the authors' version revised on 29 October 2021).
