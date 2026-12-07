# SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS is NP-complete

The decision problem SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS belongs to NP](sequencing-with-deadlines-and-changeover-4-2.md), and [SAT reduces to SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS](sat-dec-poly-many-one-red-sequencing-wit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS as a decision problem](sequencing-with-deadlines-and-changeover-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS belongs to NP](sequencing-with-deadlines-and-changeover-4-2.md)
- [SAT reduces to SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS](sat-dec-poly-many-one-red-sequencing-wit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS6] SEQUENCING WITH DEADLINES AND SET-UP TIMES, p. 238 (comment: "The related problem in which set-up times are replaced by 'changeover costs,' and we want to know if there is a schedule that meets all the deadlines and has total changeover cost at most `K`, is NP-complete even if all changeover costs are equal").
- J. Bruno and P. Downey, "Complexity of task sequencing with deadlines, set-up times and changeover costs", SIAM Journal on Computing 7 (1978), 393-404, doi:10.1137/0207031.
