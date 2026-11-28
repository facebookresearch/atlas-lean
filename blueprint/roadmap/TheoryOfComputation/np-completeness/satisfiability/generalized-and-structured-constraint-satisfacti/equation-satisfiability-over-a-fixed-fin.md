# EQUATION SATISFIABILITY over a fixed finite nonsolvable group is NP-complete

Fix a nonsolvable group `G` with a numbering `e : Fin n ≃ G`. For every such numbering, deciding whether an equation over `G` has a solution is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EQUATION SATISFIABILITY over a fixed finite nonsolvable group belongs to NP for every numbering `e` of its elements](finite-group-equation-satisfiability-mem.md), and [SAT reduces to EQUATION SATISFIABILITY over a fixed finite nonsolvable group for every numbering `e` of its elements](sat-dec-poly-many-one-red-finite-group-e.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Finite Group Equation Satisfiability Dec](finite-group-equation-satisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EQUATION SATISFIABILITY over a fixed finite nonsolvable group belongs to NP for every numbering `e` of its elements](finite-group-equation-satisfiability-mem.md)
- [SAT reduces to EQUATION SATISFIABILITY over a fixed finite nonsolvable group for every numbering `e` of its elements](sat-dec-poly-many-one-red-finite-group-e.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)
