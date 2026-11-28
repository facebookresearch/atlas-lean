# FIRST ORDER SUBSUMPTION with a fixed number `n ≥ 3` of target expressions is NP-complete

For every `n : ℕ` with `3 ≤ n`, the decision problem [FIRST ORDER SUBSUMPTION with a fixed number `n ≥ 3` of target expressions](first-order-subsumption-fixed-targets-de.md) at `n` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FIRST ORDER SUBSUMPTION with a fixed number `n ≥ 3` of target expressions belongs to NP](first-order-subsumption-fixed-targets-me.md), and [SAT reduces to FIRST ORDER SUBSUMPTION with a fixed number `n ≥ 3` of target expressions](sat-dec-poly-many-one-red-first-order-su.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [First Order Subsumption Fixed Targets Dec](first-order-subsumption-fixed-targets-de.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FIRST ORDER SUBSUMPTION with a fixed number `n ≥ 3` of target expressions belongs to NP](first-order-subsumption-fixed-targets-me.md)
- [SAT reduces to FIRST ORDER SUBSUMPTION with a fixed number `n ≥ 3` of target expressions](sat-dec-poly-many-one-red-first-order-su.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO18]; Baxter (1976, 1977).
