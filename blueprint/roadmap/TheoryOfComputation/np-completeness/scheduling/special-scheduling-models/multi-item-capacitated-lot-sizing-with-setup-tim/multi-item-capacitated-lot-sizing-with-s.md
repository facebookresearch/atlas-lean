# MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY is NP-complete

The decision problem [MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY](capacitated-lot-sizing-setup-times-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY belongs to NP](capacitated-lot-sizing-setup-times-mem-n.md), and [SAT reduces to MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY](sat-dec-poly-many-one-red-capacitated-lo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Capacitated Lot Sizing Setup Times Dec](capacitated-lot-sizing-setup-times-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY belongs to NP](capacitated-lot-sizing-setup-times-mem-n.md)
- [SAT reduces to MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY](sat-dec-poly-many-one-red-capacitated-lo.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Trigeiro, Thomas and McClain (1989); Fragkos, Degraeve and De Reyck (2016).
