# EDGE-MATCHING PUZZLE is NP-complete

The decision problem EDGE-MATCHING PUZZLE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EDGE-MATCHING PUZZLE belongs to NP](edge-matching-puzzle-mem-np.md), and [SAT reduces to EDGE-MATCHING PUZZLE](sat-dec-poly-many-one-red-edge-matching.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EDGE-MATCHING PUZZLE as a decision problem](edge-matching-puzzle-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EDGE-MATCHING PUZZLE belongs to NP](edge-matching-puzzle-mem-np.md)
- [SAT reduces to EDGE-MATCHING PUZZLE](sat-dec-poly-many-one-red-edge-matching.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. D. Demaine and M. L. Demaine, "Jigsaw puzzles, edge matching, and polyomino packing: connections and complexity", Graphs and Combinatorics 23 (2007), suppl. 1, 195-208, doi:10.1007/s00373-007-0713-4 (Theorem 3).
