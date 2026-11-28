# NUMERICAL MATCHING WITH TARGET SUMS is NP-complete

NUMERICAL MATCHING WITH TARGET SUMS is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [SP17].

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NUMERICAL MATCHING WITH TARGET SUMS belongs to NP](numerical-matching-with-target-sums-mem.md), and [SAT reduces to NUMERICAL MATCHING WITH TARGET SUMS](sat-dec-poly-many-one-red-numerical-matc.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NUMERICAL MATCHING WITH TARGET SUMS as a decision problem](numerical-matching-with-target-sums-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NUMERICAL MATCHING WITH TARGET SUMS belongs to NP](numerical-matching-with-target-sums-mem.md)
- [SAT reduces to NUMERICAL MATCHING WITH TARGET SUMS](sat-dec-poly-many-one-red-numerical-matc.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
