# TWO-PROCESSOR SCHEDULING WITH CHAIN PRECEDENCE is NP-complete

The decision problem TWO-PROCESSOR SCHEDULING WITH CHAIN PRECEDENCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [IDENTICAL PARALLEL MACHINE SCHEDULING P2|chains|Cmax belongs to NP](two-processor-chain-precedence-schedulin-2-2.md), and [SAT reduces to IDENTICAL PARALLEL MACHINE SCHEDULING P2|chains|Cmax](sat-dec-poly-many-one-red-two-processor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR SCHEDULING WITH CHAIN PRECEDENCE as a decision problem](two-processor-chain-precedence-schedulin.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [IDENTICAL PARALLEL MACHINE SCHEDULING P2|chains|Cmax belongs to NP](two-processor-chain-precedence-schedulin-2-2.md)
- [SAT reduces to IDENTICAL PARALLEL MACHINE SCHEDULING P2|chains|Cmax](sat-dec-poly-many-one-red-two-processor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Du, J. Y.-T. Leung, and G. H. Young, "Scheduling chain-structured tasks to minimize makespan and mean flow time", Information and Computation 92 (1991), 219-236, doi:10.1016/0890-5401(91)90009-Q (minimizing the makespan of a nonpreemptive schedule of chains on `m` identical processors is NP-hard in the strong sense for each fixed `m > 1`).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, table "Parallel machine problems without preemption" (`P2|chains|C_max`, minimal NP-hard in the strong sense, credited to Du, Leung, and Young 1991).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problems [SS8] MULTIPROCESSOR SCHEDULING and [SS9] PRECEDENCE CONSTRAINED SCHEDULING (the `m`-processor schedule and the parent problem).
