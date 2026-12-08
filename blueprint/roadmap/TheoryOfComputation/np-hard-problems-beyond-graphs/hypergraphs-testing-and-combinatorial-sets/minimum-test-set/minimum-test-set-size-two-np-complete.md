# MINIMUM TEST SET with tests of size at most 2 is NP-complete

The decision problem MINIMUM TEST SET with tests of size at most 2 is NP-complete: it belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: De Bontridder, Halldórsson, Halldórsson, Hurkens, Lenstra, Ravi and Stougie (2003),
Section 4, which proves the case of tests of size at most $2$ NP-hard and corrects the
polynomial-time claim in Garey and Johnson (1979), [SP6].

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM TEST SET with tests of size at most 2 belongs to NP](minimum-test-set-size-two-mem-np.md), and [SAT reduces to MINIMUM TEST SET with tests of size at most 2](sat-dec-poly-many-one-red-minimum-test-s-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM TEST SET with tests of size at most 2](minimum-test-set-size-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM TEST SET with tests of size at most 2 belongs to NP](minimum-test-set-size-two-mem-np.md)
- [SAT reduces to MINIMUM TEST SET with tests of size at most 2](sat-dec-poly-many-one-red-minimum-test-s-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
