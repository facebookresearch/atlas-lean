# MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY is NP-complete

The decision problem [MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY](capacitated-lot-sizing-setup-times-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY belongs to NP](capacitated-lot-sizing-setup-times-mem-n.md), and [SAT reduces to MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY](sat-dec-poly-many-one-red-capacitated-lo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Capacitated Lot Sizing Setup Times Dec](capacitated-lot-sizing-setup-times-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY belongs to NP](capacitated-lot-sizing-setup-times-mem-n.md)
- [SAT reduces to MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY](sat-dec-poly-many-one-red-capacitated-lo.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- W. W. Trigeiro, L. J. Thomas and J. O. McClain, "Capacitated lot sizing with setup times", Management Science 35 (1989), 353-366, doi:10.1287/mnsc.35.3.353, p. 359.
- I. Fragkos, Z. Degraeve and B. De Reyck, "A horizon decomposition approach for the capacitated lot-sizing problem with setup times", INFORMS Journal on Computing 28 (2016), 465-482, doi:10.1287/ijoc.2016.0691, Sections 3 and 6.5.1.
