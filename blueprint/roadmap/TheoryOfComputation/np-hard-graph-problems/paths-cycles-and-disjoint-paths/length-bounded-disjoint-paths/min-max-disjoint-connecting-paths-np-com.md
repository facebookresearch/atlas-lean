# MINIMUM MAXIMUM DISJOINT CONNECTING PATHS is NP-complete

The decision problem MINIMUM MAXIMUM DISJOINT CONNECTING PATHS is NP-complete: it belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Li, McCormick and Simchi-Levi (1990), whose two disjoint paths may include the edge
$\{s, t\}$, as here; Crescenzi and Kann, MINIMUM MAXIMUM DISJOINT CONNECTING PATHS, whose paths
each have at least one internal vertex, so the one-edge path is excluded there.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM MAXIMUM DISJOINT CONNECTING PATHS belongs to NP](min-max-disjoint-connecting-paths-mem-np.md), and [SAT reduces to MINIMUM MAXIMUM DISJOINT CONNECTING PATHS](sat-dec-poly-many-one-red-min-max-disjoi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM MAXIMUM DISJOINT CONNECTING PATHS](min-max-disjoint-connecting-paths-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM MAXIMUM DISJOINT CONNECTING PATHS belongs to NP](min-max-disjoint-connecting-paths-mem-np.md)
- [SAT reduces to MINIMUM MAXIMUM DISJOINT CONNECTING PATHS](sat-dec-poly-many-one-red-min-max-disjoi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
