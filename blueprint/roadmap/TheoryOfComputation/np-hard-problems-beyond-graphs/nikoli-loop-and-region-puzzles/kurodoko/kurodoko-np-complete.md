# KURODOKO (KUROMASU) is NP-complete

The decision problem KURODOKO (KUROMASU) is NP-complete: it belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: Kölker (2012), Theorem 2 (membership, with `w` and `h` in binary) and Theorem 3
(hardness: a reduction from one-in-three SAT).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KURODOKO (KUROMASU) belongs to NP](kurodoko-mem-np.md), and [SAT reduces to KURODOKO (KUROMASU)](sat-dec-poly-many-one-red-kurodoko.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem KURODOKO (KUROMASU)](kurodoko-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KURODOKO (KUROMASU) belongs to NP](kurodoko-mem-np.md)
- [SAT reduces to KURODOKO (KUROMASU)](sat-dec-poly-many-one-red-kurodoko.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
