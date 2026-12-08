# LONGEST PATH WITH FORBIDDEN PAIRS is NP-complete

The decision problem LONGEST PATH WITH FORBIDDEN PAIRS is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Crescenzi and Kann, LONGEST PATH WITH FORBIDDEN PAIRS; Garey and Johnson (1979), [GT54],
[GT39].

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP](longest-path-with-forbidden-pairs-mem-np.md), and [SAT reduces to LONGEST PATH WITH FORBIDDEN PAIRS](sat-dec-poly-many-one-red-longest-path-w.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem LONGEST PATH WITH FORBIDDEN PAIRS](longest-path-with-forbidden-pairs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP](longest-path-with-forbidden-pairs-mem-np.md)
- [SAT reduces to LONGEST PATH WITH FORBIDDEN PAIRS](sat-dec-poly-many-one-red-longest-path-w.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
