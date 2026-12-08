# MINIMUM TEST SET with unions of tests is NP-complete

The decision problem MINIMUM TEST SET with unions of tests is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [SP6], comment (Ibaraki, Kameda, and Toida, 1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM TEST SET with unions of tests belongs to NP](minimum-test-set-unions-mem-np.md), and [SAT reduces to MINIMUM TEST SET with unions of tests](sat-dec-poly-many-one-red-minimum-test-s-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM TEST SET with unions of tests](minimum-test-set-unions-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM TEST SET with unions of tests belongs to NP](minimum-test-set-unions-mem-np.md)
- [SAT reduces to MINIMUM TEST SET with unions of tests](sat-dec-poly-many-one-red-minimum-test-s-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
