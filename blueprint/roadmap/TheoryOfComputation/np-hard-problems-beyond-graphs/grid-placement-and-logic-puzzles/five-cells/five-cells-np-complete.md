# FIVE CELLS is NP-complete

The decision problem FIVE CELLS belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FIVE CELLS belongs to NP](five-cells-mem-np.md), and [SAT reduces to FIVE CELLS](sat-dec-poly-many-one-red-five-cells.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FIVE CELLS as a decision problem](five-cells-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FIVE CELLS belongs to NP](five-cells-mem-np.md)
- [SAT reduces to FIVE CELLS](sat-dec-poly-many-one-red-five-cells.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Iwamoto and T. Ide, "Five Cells and Tilepaint are NP-complete", IEICE Transactions on Information and Systems E105-D(3) (2022), 508-516, doi:10.1587/transinf.2021FCP0001.
