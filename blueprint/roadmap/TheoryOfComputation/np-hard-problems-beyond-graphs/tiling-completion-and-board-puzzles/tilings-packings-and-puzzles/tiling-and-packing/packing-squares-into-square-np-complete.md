# PACKING SQUARES INTO A SQUARE is NP-complete

The decision problem PACKING SQUARES INTO A SQUARE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PACKING SQUARES INTO A SQUARE belongs to NP](packing-squares-into-square-mem-np.md), and [SAT reduces to PACKING SQUARES INTO A SQUARE](sat-dec-poly-many-one-red-packing-square.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Packing Squares Into Square Dec](packing-squares-into-square-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PACKING SQUARES INTO A SQUARE belongs to NP](packing-squares-into-square-mem-np.md)
- [SAT reduces to PACKING SQUARES INTO A SQUARE](sat-dec-poly-many-one-red-packing-square.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Y.-T. Leung, T. W. Tam, C. S. Wong, G. H. Young and F. Y. L. Chin, "Packing squares into a square", Journal of Parallel and Distributed Computing 10 (1990), 271-275, doi:10.1016/0743-7315(90)90019-L.
