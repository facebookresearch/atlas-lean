# KD45 SATISFIABILITY is NP-complete

The decision problem KD45 SATISFIABILITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KD45 SATISFIABILITY (single-agent belief) belongs to NP](kd45-satisfiability-mem-np.md), and [SAT reduces to KD45 SATISFIABILITY (single-agent belief)](sat-dec-poly-many-one-red-kd45-satisfiab.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Kd45 Satisfiability Dec](kd45-satisfiability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KD45 SATISFIABILITY (single-agent belief) belongs to NP](kd45-satisfiability-mem-np.md)
- [SAT reduces to KD45 SATISFIABILITY (single-agent belief)](sat-dec-poly-many-one-red-kd45-satisfiab.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Y. Halpern and Y. Moses, "A guide to completeness and complexity for modal logics of knowledge and belief", Artificial Intelligence 54 (1992), 319-379, doi:10.1016/0004-3702(92)90049-4 (preliminary version: Proc. IJCAI-85, 480-490, Theorems 14 and 15).
- J. Y. Halpern and L. C. Rêgo, "Characterizing the NP-PSPACE gap in the satisfiability problem for modal logic", Journal of Logic and Computation 17 (2007), 795-806, doi:10.1093/logcom/exm029.
