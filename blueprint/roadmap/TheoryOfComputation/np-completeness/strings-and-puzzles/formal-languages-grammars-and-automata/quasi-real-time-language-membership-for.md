# QUASI-REAL-TIME LANGUAGE MEMBERSHIP for two grammars is NP-complete

The decision problem [QUASI-REAL-TIME LANGUAGE MEMBERSHIP for two grammars](quasi-real-time-language-membership-two-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUASI-REAL-TIME LANGUAGE MEMBERSHIP for two grammars belongs to NP](quasi-real-time-language-membership-two-4.md), and [SAT reduces to QUASI-REAL-TIME LANGUAGE MEMBERSHIP for two grammars](sat-dec-poly-many-one-red-quasi-real-tim.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quasi Real Time Language Membership Two Grammars Dec](quasi-real-time-language-membership-two-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUASI-REAL-TIME LANGUAGE MEMBERSHIP for two grammars belongs to NP](quasi-real-time-language-membership-two-4.md)
- [SAT reduces to QUASI-REAL-TIME LANGUAGE MEMBERSHIP for two grammars](sat-dec-poly-many-one-red-quasi-real-tim.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL18], comment; Greibach (1973a).
