# GEOMETRIC STEINER TREE in the L∞ metric is NP-complete

The decision problem GEOMETRIC STEINER TREE in the L∞ metric is NP-complete: it belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND13], comment; Garey and Johnson (1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GEOMETRIC STEINER TREE in the `L∞` metric belongs to NP](l-infinity-steiner-tree-mem-np.md), and [SAT reduces to GEOMETRIC STEINER TREE in the `L∞` metric](sat-dec-poly-many-one-red-l-infinity-ste.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem GEOMETRIC STEINER TREE in the L∞ metric](l-infinity-steiner-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GEOMETRIC STEINER TREE in the `L∞` metric belongs to NP](l-infinity-steiner-tree-mem-np.md)
- [SAT reduces to GEOMETRIC STEINER TREE in the `L∞` metric](sat-dec-poly-many-one-red-l-infinity-ste.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
