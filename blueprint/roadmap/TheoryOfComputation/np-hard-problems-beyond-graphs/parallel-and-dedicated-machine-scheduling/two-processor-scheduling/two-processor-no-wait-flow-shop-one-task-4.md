# TWO-PROCESSOR NO-WAIT FLOW SHOP WITH ONE-TASK JOBS is NP-complete

The decision problem TWO-PROCESSOR NO-WAIT FLOW SHOP WITH ONE-TASK JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING with one-task jobs belongs to NP](two-processor-no-wait-flow-shop-one-task-4-2.md), and [SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING with one-task jobs](sat-dec-poly-many-one-red-two-processor-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR NO-WAIT FLOW SHOP WITH ONE-TASK JOBS as a decision problem](two-processor-no-wait-flow-shop-one-task-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING with one-task jobs belongs to NP](two-processor-no-wait-flow-shop-one-task-4-2.md)
- [SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING with one-task jobs](sat-dec-poly-many-one-red-two-processor-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, comment on p. 242 ("NP-complete in the strong sense for m = 2 if jobs with no tasks on the first processor are allowed [Sahni and Cho, 1977b]").
- S. Sahni and Y. Cho, "Complexity of scheduling shops with no wait in process", Mathematics of Operations Research 4 (1979), 448-457, doi:10.1287/moor.4.4.448.
