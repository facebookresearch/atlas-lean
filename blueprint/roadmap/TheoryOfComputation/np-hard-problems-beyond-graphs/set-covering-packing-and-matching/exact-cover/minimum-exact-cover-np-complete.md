# MINIMUM EXACT COVER is NP-complete

The decision problem MINIMUM EXACT COVER is NP-complete: it belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: Crescenzi and Kann, MINIMUM EXACT COVER; Karp (1972).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM EXACT COVER belongs to NP](minimum-exact-cover-mem-np.md), and [SAT reduces to MINIMUM EXACT COVER](sat-dec-poly-many-one-red-minimum-exact.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM EXACT COVER](minimum-exact-cover-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM EXACT COVER belongs to NP](minimum-exact-cover-mem-np.md)
- [SAT reduces to MINIMUM EXACT COVER](sat-dec-poly-many-one-red-minimum-exact.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
