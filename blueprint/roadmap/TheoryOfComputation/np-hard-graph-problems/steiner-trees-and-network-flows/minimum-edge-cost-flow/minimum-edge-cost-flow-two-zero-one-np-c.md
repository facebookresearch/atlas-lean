# MINIMUM EDGE-COST FLOW with capacities 2 and prices 0/1 is NP-complete

The decision problem MINIMUM EDGE-COST FLOW with capacities 2 and prices 0/1 is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND32], comment (Even and Johnson, 1977, unpublished).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM EDGE-COST FLOW belongs to NP with capacities `2` and prices `0`/`1`](minimum-edge-cost-flow-two-zero-one-mem.md), and [SAT reduces to MINIMUM EDGE-COST FLOW with capacities `2` and prices `0`/`1`](sat-dec-poly-many-one-red-minimum-edge-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM EDGE-COST FLOW with capacities 2 and prices 0/1](minimum-edge-cost-flow-two-zero-one-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM EDGE-COST FLOW belongs to NP with capacities `2` and prices `0`/`1`](minimum-edge-cost-flow-two-zero-one-mem.md)
- [SAT reduces to MINIMUM EDGE-COST FLOW with capacities `2` and prices `0`/`1`](sat-dec-poly-many-one-red-minimum-edge-c.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
