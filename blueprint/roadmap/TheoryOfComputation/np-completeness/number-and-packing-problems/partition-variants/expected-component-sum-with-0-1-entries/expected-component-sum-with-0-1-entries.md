# EXPECTED COMPONENT SUM with 0/1 entries is NP-complete

The decision problem [EXPECTED COMPONENT SUM with 0/1 entries](expected-component-sum-zero-one-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXPECTED COMPONENT SUM with 0/1 entries belongs to NP](expected-component-sum-zero-one-mem-np.md), and [SAT reduces to EXPECTED COMPONENT SUM with 0/1 entries](sat-dec-poly-many-one-red-expected-compo-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Expected Component Sum Zero One Dec](expected-component-sum-zero-one-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXPECTED COMPONENT SUM with 0/1 entries belongs to NP](expected-component-sum-zero-one-mem-np.md)
- [SAT reduces to EXPECTED COMPONENT SUM with 0/1 entries](sat-dec-poly-many-one-red-expected-compo-3.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SP18], comment.
