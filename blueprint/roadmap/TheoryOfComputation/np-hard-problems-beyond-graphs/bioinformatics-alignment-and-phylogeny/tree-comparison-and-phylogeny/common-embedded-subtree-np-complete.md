# COMMON EMBEDDED SUBTREE is NP-complete

The decision problem COMMON EMBEDDED SUBTREE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMMON EMBEDDED SUBTREE belongs to NP](common-embedded-subtree-mem-np.md), and [SAT reduces to COMMON EMBEDDED SUBTREE](sat-dec-poly-many-one-red-common-embedde.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COMMON EMBEDDED SUBTREE as a decision problem](common-embedded-subtree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMMON EMBEDDED SUBTREE belongs to NP](common-embedded-subtree-mem-np.md)
- [SAT reduces to COMMON EMBEDDED SUBTREE](sat-dec-poly-many-one-red-common-embedde.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM COMMON EMBEDDED SUB-TREE.
- K. Zhang and T. Jiang, "Some MAX SNP-hard results concerning unordered labeled trees", Information Processing Letters 49 (1994), 249-254, doi:10.1016/0020-0190(94)90062-0.
- P. Kilpeläinen and H. Mannila, "Ordered and unordered tree inclusion", SIAM Journal on Computing 24(2) (1995), 340-356, doi:10.1137/S0097539791218202 (unordered tree inclusion, the case $K = |T_1|$, is NP-complete).
