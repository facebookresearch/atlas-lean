# OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS is NP-complete

The decision problem OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS belongs to NP](optimal-left-deep-join-tree-cross-produc-4.md), and [SAT reduces to OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS](sat-dec-poly-many-one-red-optimal-left-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS as a decision problem](optimal-left-deep-join-tree-cross-products-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS belongs to NP](optimal-left-deep-join-tree-cross-produc-4.md)
- [SAT reduces to OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS](sat-dec-poly-many-one-red-optimal-left-d.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Cluet and G. Moerkotte, "On the complexity of generating optimal left-deep processing trees with cross products", in *Database Theory - ICDT '95*, Lecture Notes in Computer Science 893, Springer (1995), 54-67, doi:10.1007/3-540-58907-4_6 (NP-hardness for the cost function $C_{\mathrm{out}}$, by a reduction from 3-DIMENSIONAL MATCHING, already for star queries).
- G. Moerkotte, *Building Query Compilers*, Section 3.1 (cardinalities, selectivities and $C_{\mathrm{out}}$) and Section 3.1.6 (the complexity table, "general/tree/star, left-deep, cross products: yes, ASI: NP-hard", credited to Cluet and Moerkotte).
