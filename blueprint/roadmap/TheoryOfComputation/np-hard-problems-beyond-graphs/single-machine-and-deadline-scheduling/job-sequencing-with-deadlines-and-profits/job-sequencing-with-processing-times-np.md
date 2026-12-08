# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS is NP-complete

The decision
problem of job sequencing with deadlines, processing times and profits on bitstrings is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP](job-sequencing-with-processing-times-mem.md), and [SAT reduces to JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS](sat-dec-poly-many-one-red-job-sequencing.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Job sequencing with deadlines, processing times and profits as a decision problem](job-sequencing-with-processing-times-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP](job-sequencing-with-processing-times-mem.md)
- [SAT reduces to JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS](sat-dec-poly-many-one-red-job-sequencing.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), SEQUENCING WITH DEADLINES AND PROFITS (arbitrary processing times); Richard M. Karp, "Reducibility among combinatorial problems" (1972).
