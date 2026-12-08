# DIRECTED TWO DISJOINT CONNECTING PATHS is NP-complete

The decision problem DIRECTED TWO DISJOINT CONNECTING PATHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED DISJOINT CONNECTING PATHS with `k = 2` belongs to NP](directed-two-disjoint-connecting-paths-m.md), and [SAT reduces to DIRECTED DISJOINT CONNECTING PATHS with `k = 2`](sat-dec-poly-many-one-red-directed-two-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED TWO DISJOINT CONNECTING PATHS as a decision problem](directed-two-disjoint-connecting-paths-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED DISJOINT CONNECTING PATHS with `k = 2` belongs to NP](directed-two-disjoint-connecting-paths-m.md)
- [SAT reduces to DIRECTED DISJOINT CONNECTING PATHS with `k = 2`](sat-dec-poly-many-one-red-directed-two-d.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND40] DISJOINT CONNECTING PATHS, p. 217 (the problem; its comment records that the directed version is NP-complete in general).
- S. Fortune, J. Hopcroft, and J. Wyllie, "The directed subgraph homeomorphism problem", Theoretical Computer Science 10 (1980), 111-121, doi:10.1016/0304-3975(80)90009-2 (the directed problem is NP-complete already for two pairs).
