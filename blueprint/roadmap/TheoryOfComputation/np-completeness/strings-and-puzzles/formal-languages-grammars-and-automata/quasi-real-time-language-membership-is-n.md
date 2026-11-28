# QUASI-REAL-TIME LANGUAGE MEMBERSHIP is NP-complete

The decision problem [QUASI-REAL-TIME LANGUAGE MEMBERSHIP](quasi-real-time-language-membership-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUASI-REAL-TIME LANGUAGE MEMBERSHIP belongs to NP](quasi-real-time-language-membership-mem.md), and [SAT reduces to QUASI-REAL-TIME LANGUAGE MEMBERSHIP](sat-dec-poly-many-one-red-quasi-real-tim-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quasi Real Time Language Membership Dec](quasi-real-time-language-membership-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUASI-REAL-TIME LANGUAGE MEMBERSHIP belongs to NP](quasi-real-time-language-membership-mem.md)
- [SAT reduces to QUASI-REAL-TIME LANGUAGE MEMBERSHIP](sat-dec-poly-many-one-red-quasi-real-tim-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL18]; Hunt (1973); Greibach (1973).
