# MINIMUM QUADRATIC-COST FLOW is NP-complete

The decision problem [MINIMUM QUADRATIC-COST FLOW](minimum-quadratic-cost-flow-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM QUADRATIC-COST FLOW belongs to NP](minimum-quadratic-cost-flow-mem-np.md), and [SAT reduces to MINIMUM QUADRATIC-COST FLOW](sat-dec-poly-many-one-red-minimum-quadra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Quadratic Cost Flow Dec](minimum-quadratic-cost-flow-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM QUADRATIC-COST FLOW belongs to NP](minimum-quadratic-cost-flow-mem-np.md)
- [SAT reduces to MINIMUM QUADRATIC-COST FLOW](sat-dec-poly-many-one-red-minimum-quadra.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [ND32], comment (Herrmann, 1973).
