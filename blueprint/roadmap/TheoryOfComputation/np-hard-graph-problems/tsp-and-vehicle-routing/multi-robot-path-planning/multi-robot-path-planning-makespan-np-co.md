# MULTI-ROBOT PATH PLANNING with bounded makespan is NP-complete

The decision problem MULTI-ROBOT PATH PLANNING with bounded makespan is NP-complete: it belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Surynek (2010), Theorem 1 and the membership argument that follows it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTI-ROBOT PATH PLANNING with bounded makespan belongs to NP](multi-robot-path-planning-makespan-mem-n.md), and [SAT reduces to MULTI-ROBOT PATH PLANNING with bounded makespan](sat-dec-poly-many-one-red-multi-robot-pa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MULTI-ROBOT PATH PLANNING with bounded makespan](multi-robot-path-planning-makespan-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTI-ROBOT PATH PLANNING with bounded makespan belongs to NP](multi-robot-path-planning-makespan-mem-n.md)
- [SAT reduces to MULTI-ROBOT PATH PLANNING with bounded makespan](sat-dec-poly-many-one-red-multi-robot-pa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
