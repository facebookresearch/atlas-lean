# MATRIX DOMINATION for upper triangular matrices is NP-complete

The decision problem MATRIX DOMINATION for upper triangular matrices is NP-complete: it belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [MS12], comment; Yannakakis and Gavril (1980).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MATRIX DOMINATION belongs to NP for upper triangular matrices](matrix-domination-upper-triangular-mem-n.md), and [SAT reduces to MATRIX DOMINATION for upper triangular matrices](sat-dec-poly-many-one-red-matrix-dominat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MATRIX DOMINATION for upper triangular matrices](matrix-domination-upper-triangular-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MATRIX DOMINATION belongs to NP for upper triangular matrices](matrix-domination-upper-triangular-mem-n.md)
- [SAT reduces to MATRIX DOMINATION for upper triangular matrices](sat-dec-poly-many-one-red-matrix-dominat.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
