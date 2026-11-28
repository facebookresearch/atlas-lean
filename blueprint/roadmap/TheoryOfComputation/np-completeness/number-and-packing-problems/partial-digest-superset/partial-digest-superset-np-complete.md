# PARTIAL DIGEST SUPERSET is NP-complete

PARTIAL DIGEST SUPERSET is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Cieliebak, Eidenbenz and Penna (2003), Theorem 1, prove NP-hardness, by a reduction from EQUAL SUM SUBSETS. Membership in NP holds because a solution can be taken with integer coordinates in $[0, \Sigma D + t]$, where $\Sigma D$ is the sum of the distances, so it is a certificate of polynomial size.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL DIGEST SUPERSET belongs to NP](partial-digest-superset-mem-np.md), and [SAT reduces to PARTIAL DIGEST SUPERSET](sat-dec-poly-many-one-red-partial-digest.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTIAL DIGEST SUPERSET as a decision problem](partial-digest-superset-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL DIGEST SUPERSET belongs to NP](partial-digest-superset-mem-np.md)
- [SAT reduces to PARTIAL DIGEST SUPERSET](sat-dec-poly-many-one-red-partial-digest.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
