# MINIMUM TEST SET FOR LOCATING SINGLE LINK FAILURES is NP-complete

The decision problem MINIMUM TEST SET FOR LOCATING SINGLE LINK FAILURES is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Ibaraki, Kameda and Toida (1981); Johnson (1985).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM TEST SET FOR LOCATING SINGLE LINK FAILURES belongs to NP](minimum-test-set-link-failures-mem-np.md), and [SAT reduces to MINIMUM TEST SET FOR LOCATING SINGLE LINK FAILURES](sat-dec-poly-many-one-red-minimum-test-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM TEST SET FOR LOCATING SINGLE LINK FAILURES](minimum-test-set-link-failures-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM TEST SET FOR LOCATING SINGLE LINK FAILURES belongs to NP](minimum-test-set-link-failures-mem-np.md)
- [SAT reduces to MINIMUM TEST SET FOR LOCATING SINGLE LINK FAILURES](sat-dec-poly-many-one-red-minimum-test-s.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
