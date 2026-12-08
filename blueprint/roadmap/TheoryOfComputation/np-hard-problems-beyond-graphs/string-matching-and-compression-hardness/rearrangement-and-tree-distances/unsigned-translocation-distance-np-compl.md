# UNSIGNED TRANSLOCATION DISTANCE is NP-complete

The decision problem UNSIGNED TRANSLOCATION DISTANCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNSIGNED TRANSLOCATION DISTANCE belongs to NP](unsigned-translocation-distance-mem-np.md), and [SAT reduces to UNSIGNED TRANSLOCATION DISTANCE](sat-dec-poly-many-one-red-unsigned-trans.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unsigned Translocation Distance Dec](unsigned-translocation-distance-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNSIGNED TRANSLOCATION DISTANCE belongs to NP](unsigned-translocation-distance-mem-np.md)
- [SAT reduces to UNSIGNED TRANSLOCATION DISTANCE](sat-dec-poly-many-one-red-unsigned-trans.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Zhu and L. Wang, "On the complexity of unsigned translocation distance", Theoretical Computer Science 352 (2006), 322-328, doi:10.1016/j.tcs.2005.09.078 (Section 2: the model; Theorem 3: computing the unsigned translocation distance is NP-hard).
