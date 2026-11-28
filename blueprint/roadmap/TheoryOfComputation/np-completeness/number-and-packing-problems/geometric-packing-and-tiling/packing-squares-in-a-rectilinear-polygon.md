# PACKING SQUARES IN A RECTILINEAR POLYGON is NP-complete

The decision problem [PACKING SQUARES IN A RECTILINEAR POLYGON](packing-squares-rectilinear-polygon-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PACKING SQUARES IN A RECTILINEAR POLYGON belongs to NP](packing-squares-rectilinear-polygon-mem.md), and [SAT reduces to PACKING SQUARES IN A RECTILINEAR POLYGON](sat-dec-poly-many-one-red-packing-square-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Packing Squares Rectilinear Polygon Dec](packing-squares-rectilinear-polygon-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PACKING SQUARES IN A RECTILINEAR POLYGON belongs to NP](packing-squares-rectilinear-polygon-mem.md)
- [SAT reduces to PACKING SQUARES IN A RECTILINEAR POLYGON](sat-dec-poly-many-one-red-packing-square-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Fowler, Paterson and Tanimoto (1981); Berman, Johnson, Leighton, Shor and Snyder (1990), Sections 1 and 4; Aamand, Abrahamsen, Ahle and Rasmussen (2023), Section 1.
