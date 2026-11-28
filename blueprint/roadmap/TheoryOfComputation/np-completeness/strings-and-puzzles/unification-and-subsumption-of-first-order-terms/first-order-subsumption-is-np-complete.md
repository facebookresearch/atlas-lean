# FIRST ORDER SUBSUMPTION is NP-complete

The decision problem [FIRST ORDER SUBSUMPTION](first-order-subsumption-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FIRST ORDER SUBSUMPTION belongs to NP](first-order-subsumption-mem-np.md), and [3SAT reduces to FIRST ORDER SUBSUMPTION](sat3-dec-poly-many-one-red-first-order-s.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [First Order Subsumption Dec](first-order-subsumption-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FIRST ORDER SUBSUMPTION belongs to NP](first-order-subsumption-mem-np.md)
- [3SAT reduces to FIRST ORDER SUBSUMPTION](sat3-dec-poly-many-one-red-first-order-s.md)
- [3SAT is NP-complete](../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO18]; Baxter (1976, 1977).
