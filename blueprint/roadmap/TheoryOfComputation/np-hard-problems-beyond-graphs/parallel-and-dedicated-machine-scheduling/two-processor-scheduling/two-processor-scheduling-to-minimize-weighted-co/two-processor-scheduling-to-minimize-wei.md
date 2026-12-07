# TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete

The decision problem [TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME](two-processor-weighted-completion-time-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP](two-processor-weighted-completion-time-m.md), and [SAT reduces to TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME](sat-dec-poly-many-one-red-two-processor-16.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Two Processor Weighted Completion Time Dec](two-processor-weighted-completion-time-d.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP](two-processor-weighted-completion-time-m.md)
- [SAT reduces to TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME](sat-dec-poly-many-one-red-two-processor-16.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS13] SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME, comment: remains NP-complete for `m = 2`.
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X.
- J. Bruno, E. G. Coffman, Jr. and R. Sethi, "Scheduling independent tasks to reduce mean finishing time", Communications of the ACM 17 (1974), 382-387, doi:10.1145/361011.361064.
