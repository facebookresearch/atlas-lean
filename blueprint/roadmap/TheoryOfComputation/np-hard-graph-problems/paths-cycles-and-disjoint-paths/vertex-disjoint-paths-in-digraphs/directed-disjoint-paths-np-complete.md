# DIRECTED DISJOINT PATHS is NP-complete

The decision problem DIRECTED DISJOINT PATHS
belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED DISJOINT PATHS belongs to NP](directed-disjoint-paths-mem-np.md), and [SAT reduces to DIRECTED DISJOINT PATHS](sat-dec-poly-many-one-red-directed-disjo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED DISJOINT PATHS as a decision problem](directed-disjoint-paths-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED DISJOINT PATHS belongs to NP](directed-disjoint-paths-mem-np.md)
- [SAT reduces to DIRECTED DISJOINT PATHS](sat-dec-poly-many-one-red-directed-disjo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), DISJOINT PATHS; Steven Fortune, John Hopcroft, and James Wyllie, "The directed subgraph homeomorphism problem" (1980).
