# MAXIMUM EDGE BICLIQUE is NP-complete

The decision problem MAXIMUM EDGE BICLIQUE is NP-complete: it belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: Peeters (2003).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM EDGE BICLIQUE belongs to NP](maximum-edge-biclique-mem-np.md), and [SAT reduces to MAXIMUM EDGE BICLIQUE](sat-dec-poly-many-one-red-maximum-edge-b.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAXIMUM EDGE BICLIQUE](maximum-edge-biclique-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM EDGE BICLIQUE belongs to NP](maximum-edge-biclique-mem-np.md)
- [SAT reduces to MAXIMUM EDGE BICLIQUE](sat-dec-poly-many-one-red-maximum-edge-b.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
