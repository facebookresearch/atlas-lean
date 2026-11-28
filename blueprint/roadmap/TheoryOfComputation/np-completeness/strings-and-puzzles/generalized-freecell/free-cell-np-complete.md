# GENERALIZED FREECELL is NP-complete

The decision problem GENERALIZED FREECELL belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED FREECELL belongs to NP](free-cell-mem-np.md), and [SAT reduces to GENERALIZED FREECELL](sat-dec-poly-many-one-red-free-cell.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GENERALIZED FREECELL as a decision problem](free-cell-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GENERALIZED FREECELL belongs to NP](free-cell-mem-np.md)
- [SAT reduces to GENERALIZED FREECELL](sat-dec-poly-many-one-red-free-cell.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Helmert, "Complexity results for standard benchmark domains in planning", Artificial Intelligence 143(2) (2003), 219-262, doi:10.1016/S0004-3702(02)00364-8, Section 4.3, Definitions 44 (FREECELL task) and 45 (FREECELL domain) and Theorem 46 (plan existence for FREECELL is NP-complete, even for an arbitrary fixed number of free cells).
