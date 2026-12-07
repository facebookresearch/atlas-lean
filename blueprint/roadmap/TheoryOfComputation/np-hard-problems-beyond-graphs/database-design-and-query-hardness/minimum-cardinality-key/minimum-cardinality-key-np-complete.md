# MINIMUM CARDINALITY KEY is NP-complete

The decision problem MINIMUM CARDINALITY KEY is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [SR26]; Lucchesi and Osborn (1978).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM CARDINALITY KEY belongs to NP](minimum-cardinality-key-mem-np.md), and [SAT reduces to MINIMUM CARDINALITY KEY](sat-dec-poly-many-one-red-minimum-cardin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM CARDINALITY KEY](minimum-cardinality-key-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM CARDINALITY KEY belongs to NP](minimum-cardinality-key-mem-np.md)
- [SAT reduces to MINIMUM CARDINALITY KEY](sat-dec-poly-many-one-red-minimum-cardin.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
