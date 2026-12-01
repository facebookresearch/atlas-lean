# UNDIRECTED TWO-COMMODITY INTEGRAL FLOW is NP-complete

The decision problem [UNDIRECTED TWO-COMMODITY INTEGRAL FLOW](undirected-two-commodity-integral-flow-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP](undirected-two-commodity-integral-flow-m.md), and [SAT reduces to UNDIRECTED TWO-COMMODITY INTEGRAL FLOW](sat-dec-poly-many-one-red-undirected-two-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Undirected Two Commodity Integral Flow Dec](undirected-two-commodity-integral-flow-d.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP](undirected-two-commodity-integral-flow-m.md)
- [SAT reduces to UNDIRECTED TWO-COMMODITY INTEGRAL FLOW](sat-dec-poly-many-one-red-undirected-two-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [ND39]; Even, Itai, and Shamir (1976).
