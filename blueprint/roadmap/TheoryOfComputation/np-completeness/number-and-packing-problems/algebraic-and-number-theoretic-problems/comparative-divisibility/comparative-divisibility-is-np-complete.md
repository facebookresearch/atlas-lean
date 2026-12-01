# COMPARATIVE DIVISIBILITY is NP-complete

The decision problem [COMPARATIVE DIVISIBILITY](comparative-divisibility-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMPARATIVE DIVISIBILITY belongs to NP](comparative-divisibility-mem-np.md), and [SAT reduces to COMPARATIVE DIVISIBILITY](sat-dec-poly-many-one-red-comparative-di-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Comparative Divisibility Dec](comparative-divisibility-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMPARATIVE DIVISIBILITY belongs to NP](comparative-divisibility-mem-np.md)
- [SAT reduces to COMPARATIVE DIVISIBILITY](sat-dec-poly-many-one-red-comparative-di-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN4]; Plaisted (1976, 1978).
