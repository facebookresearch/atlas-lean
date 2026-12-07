# TWO-PROCESSOR JOB-SHOP SCHEDULING WITH AT MOST THREE TASKS PER JOB is NP-complete

The decision problem TWO-PROCESSOR JOB-SHOP SCHEDULING WITH AT MOST THREE TASKS PER JOB belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOB-SHOP SCHEDULING with two processors and at most three tasks per job belongs to NP](two-processor-job-shop-three-tasks-mem-n.md), and [SAT reduces to JOB-SHOP SCHEDULING with two processors and at most three tasks per job](sat-dec-poly-many-one-red-two-processor-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR JOB-SHOP SCHEDULING WITH AT MOST THREE TASKS PER JOB as a decision problem](two-processor-job-shop-three-tasks-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JOB-SHOP SCHEDULING with two processors and at most three tasks per job belongs to NP](two-processor-job-shop-three-tasks-mem-n.md)
- [SAT reduces to JOB-SHOP SCHEDULING with two processors and at most three tasks per job](sat-dec-poly-many-one-red-two-processor-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING, p. 242 (comment: "NP-complete (in the ordinary sense) if `m = 2` and `n_j ≤ 3` for all `j ∈ J`").
- T. Gonzalez and S. Sahni, "Flowshop and jobshop schedules: complexity and approximation", Operations Research 26 (1978), 36-52, doi:10.1287/opre.26.1.36.
