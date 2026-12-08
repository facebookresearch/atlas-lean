# TWO DEDICATED PROCESSORS WITH PRECEDENCE AND UNIT TASKS is NP-complete

The decision problem TWO DEDICATED PROCESSORS WITH PRECEDENCE AND UNIT TASKS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECEDENCE CONSTRAINED SCHEDULING belongs to NP on 2 dedicated processors](two-dedicated-processor-precedence-sched-2-2.md), and [SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING on 2 dedicated processors](sat-dec-poly-many-one-red-two-dedicated.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO DEDICATED PROCESSORS WITH PRECEDENCE AND UNIT TASKS as a decision problem](two-dedicated-processor-precedence-sched.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRECEDENCE CONSTRAINED SCHEDULING belongs to NP on 2 dedicated processors](two-dedicated-processor-precedence-sched-2-2.md)
- [SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING on 2 dedicated processors](sat-dec-poly-many-one-red-two-dedicated.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS9] PRECEDENCE CONSTRAINED SCHEDULING, p. 239 (comment: "If each task `t` can only be executed by a specified processor `p(t)`, the problem is NP-complete for `m = 2` and `<` arbitrary, and for `m` arbitrary and `<` a forest, but can be solved in polynomial time for `m` arbitrary if `<` is a 'cyclic forest' [Goyal, 1976]"), citing D. K. Goyal, "Scheduling processor bound systems", Technical Report, Computer Science Department, Washington State University (1976) (not available to this formalization).
