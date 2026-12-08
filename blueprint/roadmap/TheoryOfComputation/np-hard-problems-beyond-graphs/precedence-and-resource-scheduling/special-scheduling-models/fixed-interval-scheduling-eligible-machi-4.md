# FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES is NP-complete

The decision problem FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES belongs to NP](fixed-interval-scheduling-eligible-machi-4-2.md), and [SAT reduces to FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES](sat-dec-poly-many-one-red-fixed-interval.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES as a decision problem](fixed-interval-scheduling-eligible-machi-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES belongs to NP](fixed-interval-scheduling-eligible-machi-4-2.md)
- [SAT reduces to FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES](sat-dec-poly-many-one-red-fixed-interval.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. M. Arkin and E. B. Silverberg, "Scheduling jobs with fixed start and end times", Discrete Applied Mathematics 18 (1987), 1-8, doi:10.1016/0166-218X(87)90037-0.
- D. Hermelin, Y. Itzhaki, H. Molter, and D. Shabtay, "Hardness of interval scheduling on unrelated machines", arXiv:2206.12825 (2022), Sections 1-2 (problem definition, and the statement that Arkin and Silverberg proved the problem strongly NP-hard).
