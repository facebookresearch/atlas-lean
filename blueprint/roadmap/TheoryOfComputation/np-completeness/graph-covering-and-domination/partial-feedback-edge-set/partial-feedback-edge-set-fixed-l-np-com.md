# PARTIAL FEEDBACK EDGE SET is NP-complete for every fixed `L ≥ 3`

PARTIAL FEEDBACK EDGE SET is NP-complete for every fixed `L ≥ 3`: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution (for each admissible value of the fixed parameter) lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT9], comment; Yannakakis (1978).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL FEEDBACK EDGE SET belongs to NP for every fixed `L ≥ 3`](partial-feedback-edge-set-fixed-l-mem-np.md), and [SAT reduces to PARTIAL FEEDBACK EDGE SET for every fixed `L ≥ 3`](sat-dec-poly-many-one-red-partial-feedba-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTIAL FEEDBACK EDGE SET with a fixed cycle-length bound `L` as a decision problem](fixed-ldec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL FEEDBACK EDGE SET belongs to NP for every fixed `L ≥ 3`](partial-feedback-edge-set-fixed-l-mem-np.md)
- [SAT reduces to PARTIAL FEEDBACK EDGE SET for every fixed `L ≥ 3`](sat-dec-poly-many-one-red-partial-feedba-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
