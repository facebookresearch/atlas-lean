# COMPARATIVE DIVISIBILITY with distinct elements is NP-complete

The decision problem [COMPARATIVE DIVISIBILITY with distinct elements](comparative-divisibility-distinct-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMPARATIVE DIVISIBILITY with distinct elements belongs to NP](comparative-divisibility-distinct-mem-np.md), and [SAT reduces to COMPARATIVE DIVISIBILITY with distinct elements](sat-dec-poly-many-one-red-comparative-di.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Comparative Divisibility Distinct Dec](comparative-divisibility-distinct-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMPARATIVE DIVISIBILITY with distinct elements belongs to NP](comparative-divisibility-distinct-mem-np.md)
- [SAT reduces to COMPARATIVE DIVISIBILITY with distinct elements](sat-dec-poly-many-one-red-comparative-di.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN4], comment (Garey and Johnson, unpublished).
