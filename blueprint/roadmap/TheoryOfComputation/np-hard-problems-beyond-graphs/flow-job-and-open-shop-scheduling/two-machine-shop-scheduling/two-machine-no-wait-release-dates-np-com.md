# TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES, MAKESPAN is NP-complete

The decision problem TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES (F2|r_j;no-wait|C_max) belongs to NP](two-machine-no-wait-release-dates-mem-np.md), and [SAT reduces to TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES (F2|r_j;no-wait|C_max)](sat-dec-poly-many-one-red-two-machine-no.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES, MAKESPAN as a decision problem](two-machine-no-wait-release-dates-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES (F2|r_j;no-wait|C_max) belongs to NP](two-machine-no-wait-release-dates-mem-np.md)
- [SAT reduces to TWO-MACHINE NO-WAIT FLOW SHOP WITH RELEASE DATES (F2|r_j;no-wait|C_max)](sat-dec-poly-many-one-red-two-machine-no.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Röck, "Some new results in flow shop scheduling", Zeitschrift für Operations Research 28 (1984), 1-16, doi:10.1007/BF01919082; recorded in P. Brucker and S. Knust, "Complexity results for scheduling problems" (minimal NP-hard `F2|r_i;no-wait|C_max`, Röck 1984) and in E. L. Lawler, J. K. Lenstra, A. H. G. Rinnooy Kan and D. B. Shmoys, "Sequencing and scheduling: algorithms and complexity" (1989/1993) (`F2|no wait|L_max` strongly NP-hard, Röck 1984).
