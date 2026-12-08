# COMMON SUBTREE is NP-complete

The decision problem COMMON SUBTREE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMMON SUBTREE belongs to NP](common-subtree-mem-np.md), and [SAT reduces to COMMON SUBTREE](sat-dec-poly-many-one-red-common-subtree.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COMMON SUBTREE as a decision problem](common-subtree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMMON SUBTREE belongs to NP](common-subtree-mem-np.md)
- [SAT reduces to COMMON SUBTREE](sat-dec-poly-many-one-red-common-subtree.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), entry MAXIMUM COMMON SUBTREE.
- T. Akutsu and M. M. Halldórsson, "On the approximation of largest common subtrees and largest common point sets", Theoretical Computer Science 233 (2000), 33-50, doi:10.1016/S0304-3975(97)00278-8 (conference version: Proc. ISAAC 1994, LNCS 834, 405-413, doi:10.1007/3-540-58325-4_205).
