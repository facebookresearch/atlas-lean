# TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete

The decision problem [TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME](two-processor-weighted-completion-time-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP](two-processor-weighted-completion-time-m.md), and [SAT reduces to TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME](sat-dec-poly-many-one-red-two-processor-16.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Two Processor Weighted Completion Time Dec](two-processor-weighted-completion-time-d.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP](two-processor-weighted-completion-time-m.md)
- [SAT reduces to TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME](sat-dec-poly-many-one-red-two-processor-16.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SS13], comment; Lenstra, Rinnooy Kan and Brucker (1977); Bruno, Coffman and Sethi (1974).
