# PARTIAL FEEDBACK EDGE SET is NP-complete

PARTIAL FEEDBACK EDGE SET is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT9]; Yannakakis (1978).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL FEEDBACK EDGE SET belongs to NP](partial-feedback-edge-set-mem-np.md), and [SAT reduces to PARTIAL FEEDBACK EDGE SET](sat-dec-poly-many-one-red-partial-feedba-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTIAL FEEDBACK EDGE SET as a decision problem](partial-feedback-edge-set-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL FEEDBACK EDGE SET belongs to NP](partial-feedback-edge-set-mem-np.md)
- [SAT reduces to PARTIAL FEEDBACK EDGE SET](sat-dec-poly-many-one-red-partial-feedba-3.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
