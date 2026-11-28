# PATTERN LANGUAGE MEMBERSHIP is NP-complete

The decision problem [PATTERN LANGUAGE MEMBERSHIP](pattern-language-membership-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATTERN LANGUAGE MEMBERSHIP belongs to NP](pattern-language-membership-mem-np.md), and [SAT reduces to PATTERN LANGUAGE MEMBERSHIP](sat-dec-poly-many-one-red-pattern-langua.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Pattern Language Membership Dec](pattern-language-membership-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATTERN LANGUAGE MEMBERSHIP belongs to NP](pattern-language-membership-mem-np.md)
- [SAT reduces to PATTERN LANGUAGE MEMBERSHIP](sat-dec-poly-many-one-red-pattern-langua.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Angluin (1980); Ehrenfeucht and Rozenberg (1979).
